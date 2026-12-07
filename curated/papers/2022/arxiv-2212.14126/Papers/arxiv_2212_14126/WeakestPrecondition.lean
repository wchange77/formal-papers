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

public import Papers.arxiv_2212_14126.Logic
public import Papers.arxiv_2212_14126.Termination

/-!
# Weakest Precondition, `wp_burn`, and Primitive Reasoning Rules for HeapLang^<

This module instantiates our step-indexed concurrent separation logic (`Logic.lean`) with
HeapLang^<'s operational semantics (Chapter 3 of `arXiv:2212.14126`):

## Main definitions

- `stateInterp`: state interpretation tying physical heap `σ.heap` and call permissions
  `σ.callPerms` to authoritative ghost state `●_heap σ.heap ∗ ●_CP σ.callPerms` (Section 3.1).
- `wp`: Iris-style weakest precondition `wp E e Φ`, constructed as the unique exact fixed point
  of the contractive one-step operator `wpStep`.
- `IsAtomic`: predicate for expressions whose primitive steps immediately yield a value.

## Main results

- `wp_unfold`, `wp_val`, `wp_fupd_intro`, `wp_wand`, `wp_mono`, `wp_frame_r`, `wp_frame_l`,
  `wp_fupd_post`, `wp_bind`, `wp_atomic`, `wp_lift_step`, `wp_lift_atomic_step` (Section 3.2):
  standard Iris WP calculus.
- `wp_burn` (**Lemma 3**, Section 3.1.1): weakest precondition rule for `Burn`.
- `wp_pure_headStep`, `wp_rec`, `wp_beta`, `wp_unOp`, `wp_binOp`, `wp_ite_true`, `wp_ite_false`,
  `wp_pair`, `wp_fst`, `wp_snd`, `wp_injL`, `wp_injR`, `wp_case_inl`, `wp_case_inr`,
  `wp_let_val`, `wp_seq_val`, `wp_alloc_one`, `wp_load`, `wp_store`, `wp_free`, `wp_cmpXchg_suc`,
  `wp_cmpXchg_fail`, `wp_fork`, `wp_atomicBlock`: reasoning rules for HeapLang^< primitives.
-/

public section

namespace Papers.arxiv_2212_14126

/-! ### Additional BI / later / fupd combinators -/

/-- Later-guarded wand elimination: `▷ (P -∗ Q) ∗ ▷ P ⊢ ▷ Q`. -/
public theorem later_wand_elim (P Q : IProp) :
    Entails (iSep (iLater (iWand P Q)) (iLater P)) (iLater Q) :=
  entails_trans (later_sep_equiv (iWand P Q) P).mpr (later_mono (wand_elim_l P Q))

/-- Introducing a true pure proposition on the left of a separating conjunction. -/
public theorem pure_sep_intro {P : IProp} {φ : Prop} (h : φ) :
    Entails P (iSep (iPure φ) P) :=
  entails_trans (sep_true_left_intro P) (sep_mono (pure_intro h) (entails_refl P))

/-- Monadic composition of fancy updates. -/
public theorem fupd_bind {E₁ E₂ E₃ : Mask} {P Q R : IProp}
    (h₁ : Entails P (fupd E₁ E₂ Q)) (h₂ : Entails Q (fupd E₂ E₃ R)) :
    Entails P (fupd E₁ E₃ R) :=
  entails_trans h₁ (entails_trans (fupd_mono E₁ E₂ h₂) (fupd_trans E₁ E₂ E₃ R))

/-- Eliminating a wand with the premise on the left. -/
public theorem wand_elim_r_of {R P Q : IProp} (h : Entails R (iWand P Q)) :
    Entails (iSep P R) Q :=
  entails_trans (sep_comm_entails P R) (wand_elim h)

/-- Helper to extract `P ∗ Q` from `(P ∗ Q) ∗ R` when swapping the outer factors. -/
public theorem sep_rotate_right (P Q R : IProp) :
    Entails (iSep (iSep P Q) R) (iSep (iSep P R) Q) :=
  entails_trans (sep_assoc_left P Q R)
    (entails_trans (sep_mono (entails_refl P) (sep_comm_entails Q R)) (sep_assoc_right P R Q))

/-- Dropping the left conjunct in affine BI. -/
public theorem sep_elim_r (P Q : IProp) : Entails (iSep P Q) Q :=
  entails_trans (sep_mono (true_intro P) (entails_refl Q)) (sep_true_left_elim Q)

/-- Dropping the right conjunct in affine BI. -/
public theorem sep_elim_l (P Q : IProp) : Entails (iSep P Q) P :=
  entails_trans (sep_mono (entails_refl P) (true_intro Q)) (sep_true_right_elim P)

/-! ### State interpretation and weakest precondition fixed point -/

/-- State interpretation for HeapLang^< (Section 3.1): owns the authoritative heap and the
singleton authoritative multiset of call permissions. -/
public noncomputable abbrev stateInterp (σ : State) : IProp :=
  iSep (ownHeapAuth σ.heap) (ownCPAuth σ.callPerms)

/-- Unfolding equation for `stateInterp`. -/
public theorem stateInterp_eq (σ : State) :
    stateInterp σ = iSep (ownHeapAuth σ.heap) (ownCPAuth σ.callPerms) := rfl

/-- Helper rearranging `(pointsTo l v ∗ R) ∗ stateInterp σ` to
`((ownHeapAuth σ.heap ∗ pointsTo l v) ∗ ownCPAuth σ.callPerms) ∗ R`. -/
private theorem sep_group_heap (l : Loc) (v : Val) (R : IProp) (σ : State) :
    Entails (iSep (iSep (pointsTo l v) R) (stateInterp σ))
      (iSep (iSep (iSep (ownHeapAuth σ.heap) (pointsTo l v)) (ownCPAuth σ.callPerms)) R) := by
  unfold stateInterp
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (entails_refl _) (sep_comm_entails _ _)) ?_
  refine entails_trans (sep_assoc_right _ _ _) ?_
  refine sep_mono ?_ (entails_refl _)
  refine entails_trans (sep_assoc_right _ _ _) ?_
  exact sep_mono (sep_comm_entails _ _) (entails_refl _)

/-- One-step contractive operator defining the Iris weakest precondition `wp`. -/
public noncomputable def wpStep
    (rec : Mask → Expr → (Val → IProp) → IProp)
    (E : Mask) (e : Expr) (Φ : Val → IProp) : IProp :=
  match toVal e with
  | some v => fupd E E (Φ v)
  | none =>
      iForall fun σ₁ : State =>
        iWand (stateInterp σ₁)
          (fupd E ∅ (iSep (iPure (Reducible e σ₁))
            (iForall fun κ : List Observation =>
              iForall fun e₂ : Expr =>
                iForall fun σ₂ : State =>
                  iForall fun efs : List Expr =>
                    iWand (iPure (PrimStep e σ₁ κ e₂ σ₂ efs))
                      (iLater (fupd ∅ E
                        (iSep (stateInterp σ₂)
                          (iSep (rec E e₂ Φ)
                            (bigSepL (fun ef => rec Set.univ ef (fun _ => iTrue)) efs))))))))

/-- `n`-fold iteration of `wpStep` starting from `iTrue`. -/
public noncomputable def wpIter : ℕ → Mask → Expr → (Val → IProp) → IProp
  | 0 => fun _ _ _ => iTrue
  | n + 1 => wpStep (wpIter n)

private theorem bigSepL_congr_step {α : Type*} {Φ₁ Φ₂ : α → IProp} {k : ℕ}
    (h : ∀ x w r, (Φ₁ x).holds k w r ↔ (Φ₂ x).holds k w r)
    (l : List α) (w : World k) (r : HeapLangRes) :
    (bigSepL Φ₁ l).holds k w r ↔ (bigSepL Φ₂ l).holds k w r := by
  induction l generalizing r with
  | nil => simp only [bigSepL_nil]
  | cons x xs ih =>
    simp only [bigSepL_cons, iSep_holds_iff]
    constructor <;> rintro ⟨r₁, r₂, hr, h₁, h₂⟩
    · exact ⟨r₁, r₂, hr, (h x w r₁).mp h₁, (ih r₂).mp h₂⟩
    · exact ⟨r₁, r₂, hr, (h x w r₁).mpr h₁, (ih r₂).mpr h₂⟩

private theorem fupd_congr_step {E₁ E₂ : Mask} {P Q : IProp} {k : ℕ}
    (h : ∀ j, j + 1 ≤ k → ∀ w r, P.holds (j + 1) w r ↔ Q.holds (j + 1) w r)
    (w : World k) (r : HeapLangRes) :
    (fupd E₁ E₂ P).holds k w r ↔ (fupd E₁ E₂ Q).holds k w r := by
  simp only [fupd_holds_iff]
  constructor <;> intro hf j hjk w' r_f r_w hw' hws hv
  · obtain ⟨w'', r', r_w', hwe, hws', hv', hp⟩ := hf j hjk w' r_f r_w hw' hws hv
    exact ⟨w'', r', r_w', hwe, hws', hv', (h j hjk w'' r').mp hp⟩
  · obtain ⟨w'', r', r_w', hwe, hws', hv', hq⟩ := hf j hjk w' r_f r_w hw' hws hv
    exact ⟨w'', r', r_w', hwe, hws', hv', (h j hjk w'' r').mpr hq⟩

private theorem wpStep_contractive {rec₁ rec₂ : Mask → Expr → (Val → IProp) → IProp} {k : ℕ}
    (hagree : ∀ j < k, ∀ E e Φ w r, (rec₁ E e Φ).holds j w r ↔ (rec₂ E e Φ).holds j w r) :
    ∀ j ≤ k, ∀ E e Φ w r, (wpStep rec₁ E e Φ).holds j w r ↔ (wpStep rec₂ E e Φ).holds j w r := by
  intro j hjk E e Φ w r
  unfold wpStep
  cases toVal e with
  | some v => rfl
  | none =>
    simp only [iForall_holds_iff, iWand_holds_iff]
    suffices hbody : ∀ σ₁ i (hij : i ≤ j) w' r',
        (fupd E ∅ (iSep (iPure (Reducible e σ₁))
          (iForall fun κ => iForall fun e₂ => iForall fun σ₂ => iForall fun efs =>
            iWand (iPure (PrimStep e σ₁ κ e₂ σ₂ efs))
              (iLater (fupd ∅ E (iSep (stateInterp σ₂) (iSep (rec₁ E e₂ Φ)
                (bigSepL (fun ef => rec₁ Set.univ ef (fun _ => iTrue)) efs)))))))).holds i w' r' ↔
        (fupd E ∅ (iSep (iPure (Reducible e σ₁))
          (iForall fun κ => iForall fun e₂ => iForall fun σ₂ => iForall fun efs =>
            iWand (iPure (PrimStep e σ₁ κ e₂ σ₂ efs))
              (iLater (fupd ∅ E (iSep (stateInterp σ₂) (iSep (rec₂ E e₂ Φ)
                (bigSepL (fun ef => rec₂ Set.univ ef (fun _ => iTrue)) efs)))))))).holds i w' r' by
      constructor <;> intro h σ₁ i hij w' r' hw' hv hs
      · exact (hbody σ₁ i hij w' (ResourceAlgebra.op r r')).mp (h σ₁ i hij w' r' hw' hv hs)
      · exact (hbody σ₁ i hij w' (ResourceAlgebra.op r r')).mpr (h σ₁ i hij w' r' hw' hv hs)
    intro σ₁ i hij w' r'
    refine fupd_congr_step (fun m hm w'' r'' => ?_) w' r'
    have hmk : m + 1 ≤ k := hm.trans (hij.trans hjk)
    suffices hstep : ∀ (κ : List Observation) (e₂ : Expr) (σ₂ : State) (efs : List Expr)
        (l : ℕ) (hl : l ≤ m + 1) (wl : World l) (rl : HeapLangRes),
        (iLater (fupd ∅ E (iSep (stateInterp σ₂) (iSep (rec₁ E e₂ Φ)
          (bigSepL (fun ef => rec₁ Set.univ ef (fun _ => iTrue)) efs))))).holds l wl rl ↔
        (iLater (fupd ∅ E (iSep (stateInterp σ₂) (iSep (rec₂ E e₂ Φ)
          (bigSepL (fun ef => rec₂ Set.univ ef (fun _ => iTrue)) efs))))).holds l wl rl by
      simp only [iSep_holds_iff, iForall_holds_iff, iWand_holds_iff]
      constructor <;> rintro ⟨r₁, r₂, hr, hred, hall⟩
      · refine ⟨r₁, r₂, hr, hred, fun κ e₂ σ₂ efs l hl wl rl hwl hvl hp => ?_⟩
        exact (hstep κ e₂ σ₂ efs l hl wl _).mp (hall κ e₂ σ₂ efs l hl wl rl hwl hvl hp)
      · refine ⟨r₁, r₂, hr, hred, fun κ e₂ σ₂ efs l hl wl rl hwl hvl hp => ?_⟩
        exact (hstep κ e₂ σ₂ efs l hl wl _).mpr (hall κ e₂ σ₂ efs l hl wl rl hwl hvl hp)
    intro κ e₂ σ₂ efs l hl wl rl
    cases l with
    | zero => simp only [iLater_holds_zero]
    | succ l =>
      simp only [iLater_holds_succ]
      refine fupd_congr_step (fun t ht wt rt => ?_) wl.stepDown rl
      have htk : t + 1 < k := by omega
      simp only [iSep_holds_iff]
      constructor <;> rintro ⟨a, b, hab, hs, c, d, hcd, hrec, hbig⟩
      · exact ⟨a, b, hab, hs, c, d, hcd, (hagree (t + 1) htk E e₂ Φ wt c).mp hrec,
          (bigSepL_congr_step (fun ef => hagree (t + 1) htk Set.univ ef (fun _ => iTrue))
            efs wt d).mp hbig⟩
      · exact ⟨a, b, hab, hs, c, d, hcd, (hagree (t + 1) htk E e₂ Φ wt c).mpr hrec,
          (bigSepL_congr_step (fun ef => hagree (t + 1) htk Set.univ ef (fun _ => iTrue))
            efs wt d).mpr hbig⟩

private theorem wpIter_stable :
    ∀ (k n : ℕ), k ≤ n → ∀ E e Φ w r,
      (wpIter (n + 1) E e Φ).holds k w r ↔ (wpIter (k + 1) E e Φ).holds k w r := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n hkn E e Φ w r
    refine wpStep_contractive (k := k) (fun j hjk E' e' Φ' w' r' => ?_) k (le_refl k) E e Φ w r
    have hjn : j < n := lt_of_lt_of_le hjk hkn
    cases n with
    | zero => omega
    | succ n =>
      cases k with
      | zero => omega
      | succ k =>
        have hj1 : j ≤ n := Nat.le_of_lt_succ hjn
        have hj2 : j ≤ k := Nat.le_of_lt_succ hjk
        exact (ih j hjk n hj1 E' e' Φ' w' r').trans (ih j hjk k hj2 E' e' Φ' w' r').symm

/-- Weakest precondition `wp E e Φ` for HeapLang^< (Chapter 3 of `arXiv:2212.14126`), defined
as the exact unique fixed point of `wpStep`. -/
public noncomputable def wp (E : Mask) (e : Expr) (Φ : Val → IProp) : IProp where
  holds k w r := (wpIter (k + 1) E e Φ).holds k w r
  mono_step {j k w r} hjk h := by
    have hstep := (wpIter (k + 1) E e Φ).mono_step hjk h
    exact (wpIter_stable j k hjk E e Φ (World.restrict hjk w) r).mp hstep
  mono_world {k w₁ w₂ r} hw h := (wpIter (k + 1) E e Φ).mono_world hw h
  mono_res {k w r r'} hv h := (wpIter (k + 1) E e Φ).mono_res hv h

/-- Exact fixed-point unfolding equation `wp E e Φ = wpStep wp E e Φ`. -/
public theorem wp_unfold (E : Mask) (e : Expr) (Φ : Val → IProp) :
    wp E e Φ = wpStep wp E e Φ := by
  apply IProp.ext
  funext k w r
  apply propext
  change (wpIter (k + 1) E e Φ).holds k w r ↔ (wpStep wp E e Φ).holds k w r
  refine wpStep_contractive (k := k) (fun j hjk E' e' Φ' w' r' => ?_) k (le_refl k) E e Φ w r
  cases k with
  | zero => omega
  | succ k =>
    exact wpIter_stable j k (Nat.le_of_lt_succ hjk) E' e' Φ' w' r'

/-- Exact unfolding of `wp` on a value expression. -/
public theorem wp_val_eq (E : Mask) (v : Val) (Φ : Val → IProp) :
    wp E (.val v) Φ = fupd E E (Φ v) := by
  rw [wp_unfold, wpStep]
  rfl

/-- Exact unfolding of `wp` on a non-value expression. -/
public theorem wp_not_val_eq (E : Mask) {e : Expr} (hval : toVal e = none) (Φ : Val → IProp) :
    wp E e Φ =
      iForall fun σ₁ : State =>
        iWand (stateInterp σ₁)
          (fupd E ∅ (iSep (iPure (Reducible e σ₁))
            (iForall fun κ : List Observation =>
              iForall fun e₂ : Expr =>
                iForall fun σ₂ : State =>
                  iForall fun efs : List Expr =>
                    iWand (iPure (PrimStep e σ₁ κ e₂ σ₂ efs))
                      (iLater (fupd ∅ E
                        (iSep (stateInterp σ₂)
                          (iSep (wp E e₂ Φ)
                            (bigSepL (fun ef => wp Set.univ ef (fun _ => iTrue)) efs)))))))) := by
  rw [wp_unfold, wpStep, hval]

/-! ### Core WP structural rules -/

/-- Value rule: `Φ v ⊢ wp E (Val v) Φ`. -/
public theorem wp_val (E : Mask) (v : Val) (Φ : Val → IProp) :
    Entails (Φ v) (wp E (.val v) Φ) := by
  rw [wp_unfold]
  exact fupd_intro E (Φ v)

/-- Fancy update absorption before `wp`: `(|={E, E}=> wp E e Φ) ⊢ wp E e Φ`. -/
public theorem wp_fupd_intro (E : Mask) (e : Expr) (Φ : Val → IProp) :
    Entails (fupd E E (wp E e Φ)) (wp E e Φ) := by
  rw [wp_unfold]
  unfold wpStep
  cases toVal e with
  | some v => exact fupd_trans E E E (Φ v)
  | none =>
    refine forall_intro fun σ₁ => wand_intro ?_
    refine fupd_bind (fupd_frame_r E E _ (stateInterp σ₁)) ?_
    exact entails_trans (sep_mono (forall_elim _ σ₁) (entails_refl _)) (wand_elim_l _ _)

/-- Shared state-quantifier framing helper for structural `wp` induction rules (`wp_wand`,
`wp_fupd_post`, `wp_bind`). -/
private theorem wp_step_frame_state {E : Mask} {R : IProp} {P₁ P₂ Q₁ Q₂ : State → IProp}
    (hP : ∀ σ₁, Entails (P₁ σ₁) (P₂ σ₁))
    (hQ : ∀ σ₁, Entails (iSep R (Q₁ σ₁)) (Q₂ σ₁)) :
    Entails
      (iSep R (iForall fun σ₁ => iWand (stateInterp σ₁) (fupd E ∅ (iSep (P₁ σ₁) (Q₁ σ₁)))))
      (iForall fun σ₁ => iWand (stateInterp σ₁) (fupd E ∅ (iSep (P₂ σ₁) (Q₂ σ₁)))) := by
  refine forall_intro fun σ₁ => wand_intro ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (entails_refl _)
    (entails_trans (sep_mono (forall_elim _ σ₁) (entails_refl _)) (wand_elim_l _ _))) ?_
  refine entails_trans (fupd_frame_l E ∅ _ _) (fupd_mono E ∅ ?_)
  refine entails_trans (sep_assoc_right _ _ _) ?_
  refine entails_trans (sep_rotate_right _ _ _) ?_
  refine entails_trans (sep_comm_entails _ _) ?_
  exact sep_mono (hP σ₁) (hQ σ₁)

/-- Monotonicity / wand rule for `wp`:
`wp E e Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ wp E e Ψ`. Proved cleanly inside the logic via Löb induction. -/
public theorem wp_wand (E : Mask) (e : Expr) (Φ Ψ : Val → IProp) :
    Entails (iSep (wp E e Φ) (iForall fun v => iWand (Φ v) (Ψ v))) (wp E e Ψ) := by
  let impl : IProp := iForall fun v => iWand (Φ v) (Ψ v)
  let Goal : IProp := iForall fun e => iWand (wp E e Φ) (iWand impl (wp E e Ψ))
  have hGoal : ValidIProp Goal := by
    refine loeb_valid (forall_intro fun e => wand_intro (wand_intro ?_))
    rw [wp_unfold E e Φ, wp_unfold E e Ψ]
    unfold wpStep
    cases toVal e with
    | some v =>
      refine entails_trans (sep_mono (sep_elim_r _ _) (entails_refl _)) ?_
      refine entails_trans (fupd_frame_r E E (Φ v) impl) (fupd_mono E E ?_)
      exact entails_trans (sep_mono (entails_refl _) (forall_elim _ v)) (wand_elim_r _ _)
    | none =>
      refine entails_trans (sep_rotate_right _ _ _) ?_
      refine wp_step_frame_state (fun _ => entails_refl _) (fun σ₁ => ?_)
      refine forall_intro fun κ => forall_intro fun e₂ => forall_intro fun σ₂ =>
        forall_intro fun efs => wand_intro ?_
      -- Eliminate `PrimStep` and move `impl` under `▷` alongside `▷ Goal`.
      refine entails_trans (sep_assoc_left _ _ _) ?_
      refine entails_trans (sep_mono (entails_refl _)
        (entails_trans (sep_mono (entails_trans (forall_elim _ κ)
          (entails_trans (forall_elim _ e₂)
            (entails_trans (forall_elim _ σ₂) (forall_elim _ efs)))) (entails_refl _))
          (wand_elim_l _ _))) ?_
      refine entails_trans (sep_mono (sep_mono (entails_refl _) (later_intro impl))
        (entails_refl _)) ?_
      refine entails_trans (sep_mono (later_sep_equiv Goal impl).mpr (entails_refl _)) ?_
      refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
      refine entails_trans (fupd_frame_l ∅ E _ _) (fupd_mono ∅ E ?_)
      -- Inside `|={∅, E}=>`: apply `Goal e₂` to `wp E e₂ Φ` and `impl`.
      refine entails_trans (sep_assoc_right _ _ _) ?_
      refine entails_trans (sep_mono (sep_comm_entails _ _) (entails_refl _)) ?_
      refine entails_trans (sep_assoc_left _ _ _) ?_
      refine sep_mono (entails_refl _) ?_
      refine entails_trans (sep_assoc_right _ _ _) ?_
      refine sep_mono ?_ (entails_refl _)
      refine entails_trans (sep_rotate_right _ _ _) ?_
      refine entails_trans (sep_mono
        (entails_trans (sep_mono (forall_elim _ e₂) (entails_refl _)) (wand_elim_l _ _))
        (entails_refl _)) ?_
      exact wand_elim_l impl (wp E e₂ Ψ)
  refine entails_trans (sep_true_left_intro _) ?_
  refine entails_trans (sep_mono (entails_trans hGoal (forall_elim _ e)) (entails_refl _)) ?_
  refine entails_trans (sep_assoc_right _ _ _) ?_
  exact entails_trans (sep_mono (wand_elim_l _ _) (entails_refl _)) (wand_elim_l _ _)

/-- Monotonicity of `wp` in its postcondition. -/
public theorem wp_mono (E : Mask) (e : Expr) {Φ Ψ : Val → IProp}
    (h : ∀ v, Entails (Φ v) (Ψ v)) : Entails (wp E e Φ) (wp E e Ψ) := by
  refine entails_trans (sep_true_right_intro _) ?_
  refine entails_trans (sep_mono (entails_refl _)
    (forall_intro fun v => wand_intro (entails_trans (sep_true_left_elim _) (h v)))) ?_
  exact wp_wand E e Φ Ψ

/-- Framing a proposition on the right of `wp`. -/
public theorem wp_frame_r (E : Mask) (e : Expr) (Φ : Val → IProp) (R : IProp) :
    Entails (iSep (wp E e Φ) R) (wp E e fun v => iSep (Φ v) R) := by
  refine entails_trans (sep_mono (entails_refl _) ?_) (wp_wand E e Φ (fun v => iSep (Φ v) R))
  exact forall_intro fun v => wand_intro (sep_comm_entails R (Φ v))

/-- Framing a proposition on the left of `wp`. -/
public theorem wp_frame_l (E : Mask) (e : Expr) (Φ : Val → IProp) (R : IProp) :
    Entails (iSep R (wp E e Φ)) (wp E e fun v => iSep R (Φ v)) := by
  refine entails_trans (sep_comm_entails _ _) ?_
  refine entails_trans (wp_frame_r E e Φ R) ?_
  exact wp_mono E e fun v => sep_comm_entails (Φ v) R

/-- Fancy update absorption in the postcondition of `wp`. -/
public theorem wp_fupd_post (E : Mask) (e : Expr) (Φ : Val → IProp) :
    Entails (wp E e fun v => fupd E E (Φ v)) (wp E e Φ) := by
  let Goal : IProp := iForall fun e => iWand (wp E e fun v => fupd E E (Φ v)) (wp E e Φ)
  have hGoal : ValidIProp Goal := by
    refine loeb_valid (forall_intro fun e => wand_intro ?_)
    rw [wp_unfold E e (fun v => fupd E E (Φ v)), wp_unfold E e Φ]
    unfold wpStep
    cases toVal e with
    | some v =>
      exact entails_trans (sep_elim_r _ _) (fupd_trans E E E (Φ v))
    | none =>
      refine wp_step_frame_state (fun _ => entails_refl _) (fun σ₁ => ?_)
      refine forall_intro fun κ => forall_intro fun e₂ => forall_intro fun σ₂ =>
        forall_intro fun efs => wand_intro ?_
      refine entails_trans (sep_assoc_left _ _ _) ?_
      refine entails_trans (sep_mono (entails_refl _)
        (entails_trans (sep_mono (entails_trans (forall_elim _ κ)
          (entails_trans (forall_elim _ e₂)
            (entails_trans (forall_elim _ σ₂) (forall_elim _ efs)))) (entails_refl _))
          (wand_elim_l _ _))) ?_
      refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
      refine entails_trans (fupd_frame_l ∅ E _ _) (fupd_mono ∅ E ?_)
      refine entails_trans (sep_assoc_right _ _ _) ?_
      refine entails_trans (sep_rotate_right _ _ _) ?_
      refine entails_trans (sep_comm_entails _ _) ?_
      refine sep_mono (entails_refl _) ?_
      refine entails_trans (sep_comm_entails _ _) ?_
      refine entails_trans (sep_rotate_right _ _ _) ?_
      refine sep_mono ?_ (entails_refl _)
      exact entails_trans (sep_comm_entails _ _)
        (entails_trans (sep_mono (forall_elim _ e₂) (entails_refl _)) (wand_elim_l _ _))
  refine entails_trans (sep_true_left_intro _) ?_
  exact entails_trans (sep_mono (entails_trans hGoal (forall_elim _ e)) (entails_refl _))
    (wand_elim_l _ _)

/-- Evaluation-context bind rule for `wp`:
`wp E e (fun v => wp E (K.fill (Val v)) Φ) ⊢ wp E (K.fill e) Φ`. -/
public theorem wp_bind (E : Mask) (K : Ectx) (e : Expr) (Φ : Val → IProp) :
    Entails (wp E e fun v => wp E (K.fill (.val v)) Φ) (wp E (K.fill e) Φ) := by
  let Goal : IProp :=
    iForall fun e => iWand (wp E e fun v => wp E (K.fill (.val v)) Φ) (wp E (K.fill e) Φ)
  have hGoal : ValidIProp Goal := by
    refine loeb_valid (forall_intro fun e => wand_intro ?_)
    cases hval : toVal e with
    | some v =>
      have he : e = .val v := toVal_eq_some_iff.mp hval
      subst he
      refine entails_trans (sep_elim_r _ _) ?_
      rw [wp_unfold E (.val v)]
      exact wp_fupd_intro E (K.fill (.val v)) Φ
    | none =>
      have hne : ∀ v, e ≠ .val v := toVal_eq_none_iff.mp hval
      have hKval : toVal (K.fill e) = none := by
        rw [toVal_eq_none_iff]
        intro v hv
        exact hne v ((Ectx.fill_eq_val_iff K e v).mp hv).2
      rw [wp_unfold E e, wp_unfold E (K.fill e)]
      unfold wpStep
      rw [hval, hKval]
      refine wp_step_frame_state
        (fun _ => pure_elim' fun hred => pure_intro (fill_reducible K hred)) (fun σ₁ => ?_)
      refine forall_intro fun κ => forall_intro fun e₂' => forall_intro fun σ₂ =>
        forall_intro fun efs => wand_intro ?_
      refine entails_trans (sep_comm_entails _ _) ?_
      refine pure_elim fun hprimK => ?_
      obtain ⟨e₂, rfl, hprim⟩ := fill_primStep_inv K hne hprimK
      refine entails_trans (sep_mono (entails_refl _)
        (entails_trans (sep_true_right_intro _)
          (entails_trans (sep_mono (entails_trans (forall_elim _ κ)
            (entails_trans (forall_elim _ e₂)
              (entails_trans (forall_elim _ σ₂) (forall_elim _ efs)))) (pure_intro hprim))
            (wand_elim_l _ _)))) ?_
      refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
      refine entails_trans (fupd_frame_l ∅ E _ _) (fupd_mono ∅ E ?_)
      refine entails_trans (sep_assoc_right _ _ _) ?_
      refine entails_trans (sep_rotate_right _ _ _) ?_
      refine entails_trans (sep_comm_entails _ _) ?_
      refine sep_mono (entails_refl _) ?_
      refine entails_trans (sep_comm_entails _ _) ?_
      refine entails_trans (sep_rotate_right _ _ _) ?_
      refine sep_mono ?_ (entails_refl _)
      exact entails_trans (sep_comm_entails _ _)
        (entails_trans (sep_mono (forall_elim _ e₂) (entails_refl _)) (wand_elim_l _ _))
  refine entails_trans (sep_true_left_intro _) ?_
  exact entails_trans (sep_mono (entails_trans hGoal (forall_elim _ e)) (entails_refl _))
    (wand_elim_l _ _)

/-! ### Atomicity, `wp_atomic`, and lifting lemmas (Section 3.2) -/

/-- An expression `e` is atomic if every primitive step from `e` immediately produces a value. -/
public def IsAtomic (e : Expr) : Prop :=
  ∀ σ₁ κ e₂ σ₂ efs, PrimStep e σ₁ κ e₂ σ₂ efs → (toVal e₂).isSome

/-- Atomic mask-opening rule:
`(|={E₁, E₂}=> wp E₂ e (fun v => |={E₂, E₁}=> Φ v)) ⊢ wp E₁ e Φ` for any atomic expression `e`. -/
public theorem wp_atomic (E₁ E₂ : Mask) {e : Expr} (hat : IsAtomic e) (Φ : Val → IProp) :
    Entails (fupd E₁ E₂ (wp E₂ e fun v => fupd E₂ E₁ (Φ v))) (wp E₁ e Φ) := by
  rw [wp_unfold E₁ e Φ]
  unfold wpStep
  cases hval : toVal e with
  | some v =>
    have hwp : wp E₂ e (fun v => fupd E₂ E₁ (Φ v)) = fupd E₂ E₂ (fupd E₂ E₁ (Φ v)) := by
      rw [wp_unfold, wpStep, hval]
    rw [hwp]
    exact fupd_bind (fupd_mono E₁ E₂ (fupd_trans E₂ E₂ E₁ (Φ v))) (entails_refl _)
  | none =>
    refine forall_intro fun σ₁ => wand_intro ?_
    refine fupd_bind (fupd_frame_r E₁ E₂ _ (stateInterp σ₁)) ?_
    have hwp : wp E₂ e (fun v => fupd E₂ E₁ (Φ v)) =
        wpStep wp E₂ e (fun v => fupd E₂ E₁ (Φ v)) := wp_unfold _ _ _
    rw [hwp]
    unfold wpStep
    rw [hval]
    refine entails_trans (sep_mono (forall_elim _ σ₁) (entails_refl _)) ?_
    refine entails_trans (wand_elim_l _ _) (fupd_mono E₂ ∅ ?_)
    refine sep_mono (entails_refl _) ?_
    refine forall_intro fun κ => forall_intro fun e₂ => forall_intro fun σ₂ =>
      forall_intro fun efs => wand_intro ?_
    refine entails_trans (sep_comm_entails _ _) ?_
    refine pure_elim fun hprim => ?_
    have his : (toVal e₂).isSome := hat σ₁ κ e₂ σ₂ efs hprim
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp his
    refine entails_trans (sep_true_right_intro _) ?_
    refine entails_trans (sep_mono (entails_trans (forall_elim _ κ)
      (entails_trans (forall_elim _ e₂)
        (entails_trans (forall_elim _ σ₂) (forall_elim _ efs)))) (pure_intro hprim)) ?_
    refine entails_trans (wand_elim_l _ _) (later_mono ?_)
    refine fupd_bind (entails_refl _) ?_
    have hwp2 : wp E₂ e₂ (fun v => fupd E₂ E₁ (Φ v)) = fupd E₂ E₂ (fupd E₂ E₁ (Φ v)) := by
      rw [wp_unfold, wpStep, hv]
    rw [hwp2]
    refine entails_trans (sep_mono (entails_refl _)
      (entails_trans (sep_mono (fupd_trans E₂ E₂ E₁ (Φ v)) (entails_refl _))
        (fupd_frame_r E₂ E₁ _ _))) ?_
    refine entails_trans (fupd_frame_l E₂ E₁ _ _) (fupd_mono E₂ E₁ ?_)
    refine sep_mono (entails_refl _) (sep_mono ?_ (entails_refl _))
    rw [toVal_eq_some_iff.mp hv]
    exact wp_val E₁ v Φ

/-- Direct unfolding lifting rule for a non-value expression `e`. -/
public theorem wp_lift_step (E : Mask) {e : Expr} (hne : toVal e = none) (Φ : Val → IProp) :
    Entails
      (iForall fun σ₁ => iWand (stateInterp σ₁)
        (fupd E ∅ (iSep (iPure (Reducible e σ₁))
          (iForall fun κ => iForall fun e₂ => iForall fun σ₂ => iForall fun efs =>
            iWand (iPure (PrimStep e σ₁ κ e₂ σ₂ efs))
              (iLater (fupd ∅ E
                (iSep (stateInterp σ₂)
                  (iSep (wp E e₂ Φ)
                    (bigSepL (fun ef => wp Set.univ ef (fun _ => iTrue)) efs)))))))))
      (wp E e Φ) := by
  rw [wp_unfold, wpStep, hne]
  exact entails_refl _

/-- Iris `lifting.wp_lift_atomic_step` (Section 3.2): lifts an atomic step whose post-state
returns a value `e₂ = Val v` and closes mask `E₂` back to `E₁`. -/
public theorem wp_lift_atomic_step (E₁ E₂ : Mask) {e : Expr} (hne : toVal e = none)
    (Φ : Val → IProp) :
    Entails
      (iForall fun σ₁ => iWand (stateInterp σ₁)
        (fupd E₁ ∅ (iSep (iPure (Reducible e σ₁))
          (iForall fun κ => iForall fun e₂ => iForall fun σ₂ => iForall fun efs =>
            iWand (iPure (PrimStep e σ₁ κ e₂ σ₂ efs))
              (iLater (fupd ∅ E₂
                (iSep (stateInterp σ₂)
                  (iSep (iExists fun v => iSep (iPure (e₂ = .val v)) (fupd E₂ E₁ (Φ v)))
                    (bigSepL (fun ef => wp Set.univ ef (fun _ => iTrue)) efs)))))))))
      (wp E₁ e Φ) := by
  refine entails_trans ?_ (wp_lift_step E₁ hne Φ)
  refine forall_intro fun σ₁ => wand_intro ?_
  refine entails_trans (sep_mono (forall_elim _ σ₁) (entails_refl _)) ?_
  refine entails_trans (wand_elim_l _ _) (fupd_mono E₁ ∅ ?_)
  refine sep_mono (entails_refl _) ?_
  refine forall_intro fun κ => forall_intro fun e₂ => forall_intro fun σ₂ =>
    forall_intro fun efs => wand_intro ?_
  refine entails_trans (sep_mono (entails_trans (forall_elim _ κ)
    (entails_trans (forall_elim _ e₂)
      (entails_trans (forall_elim _ σ₂) (forall_elim _ efs)))) (entails_refl _)) ?_
  refine entails_trans (wand_elim_l _ _) (later_mono ?_)
  refine fupd_bind (entails_refl _) ?_
  -- Pull out `∃ v, ⌜e₂ = .val v⌝ ∗ |={E₂, E₁}=> Φ v` and frame `stateInterp σ₂` + `bigSepL`.
  refine entails_trans (sep_mono (entails_refl _) (sep_exists_left _ _)) ?_
  refine entails_trans (sep_exists_right _ _) (exists_elim fun v => ?_)
  refine entails_trans (sep_mono (entails_refl _) (sep_assoc_left _ _ _)) ?_
  refine entails_trans (sep_assoc_right _ _ _) ?_
  refine entails_trans (sep_mono (sep_comm_entails _ _) (entails_refl _)) ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine pure_elim fun he₂ => ?_
  subst he₂
  refine entails_trans (sep_mono (entails_refl _) (fupd_frame_r E₂ E₁ _ _)) ?_
  refine entails_trans (fupd_frame_l E₂ E₁ _ _) (fupd_mono E₂ E₁ ?_)
  exact sep_mono (entails_refl _) (sep_mono (wp_val E₁ v Φ) (entails_refl _))

/-- Mask-preserving step lifting helper: runs step updates at empty mask `∅`, automatically
shrinking `E → ∅` before the step and restoring `∅ → E` afterwards. -/
public theorem wp_lift_step_same_mask (E : Mask) {e : Expr} (hne : toVal e = none)
    (Φ : Val → IProp) :
    Entails
      (iForall fun σ₁ => iWand (stateInterp σ₁)
        (fupd ∅ ∅ (iSep (iPure (Reducible e σ₁))
          (iForall fun κ => iForall fun e₂ => iForall fun σ₂ => iForall fun efs =>
            iWand (iPure (PrimStep e σ₁ κ e₂ σ₂ efs))
              (iLater (fupd ∅ ∅
                (iSep (stateInterp σ₂)
                  (iSep (wp E e₂ Φ)
                    (bigSepL (fun ef => wp Set.univ ef (fun _ => iTrue)) efs)))))))))
      (wp E e Φ) := by
  refine entails_trans ?_ (wp_lift_step E hne Φ)
  refine forall_intro fun σ₁ => wand_intro ?_
  refine entails_trans (sep_true_left_intro _) ?_
  refine entails_trans (sep_mono (fupd_mask_subseteq (Set.empty_subset E)) (entails_refl _)) ?_
  refine fupd_bind (fupd_frame_r E ∅ _ _) ?_
  refine entails_trans (sep_mono (entails_refl _)
    (entails_trans (sep_mono (forall_elim _ σ₁) (entails_refl _)) (wand_elim_l _ _))) ?_
  refine entails_trans (fupd_frame_l ∅ ∅ _ _) (fupd_mono ∅ ∅ ?_)
  refine entails_trans (sep_assoc_right _ _ _) ?_
  refine entails_trans (sep_rotate_right _ _ _) ?_
  refine entails_trans (sep_comm_entails _ _) ?_
  refine sep_mono (entails_refl _) ?_
  refine forall_intro fun κ => forall_intro fun e₂ => forall_intro fun σ₂ =>
    forall_intro fun efs => wand_intro ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (later_intro _)
    (entails_trans (sep_mono (entails_trans (forall_elim _ κ)
      (entails_trans (forall_elim _ e₂)
        (entails_trans (forall_elim _ σ₂) (forall_elim _ efs)))) (entails_refl _))
      (wand_elim_l _ _))) ?_
  refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
  refine fupd_bind (fupd_frame_l ∅ ∅ _ _) ?_
  refine entails_trans (fupd_frame_r ∅ E _ _) (fupd_mono ∅ E ?_)
  exact sep_elim_r _ _

/-- Head-step inversion helper for expressions with no non-value subredexes. -/
public theorem headStep_of_primStep_noSubRedex {e₁ e₂ : Expr} {σ₁ σ₂ : State}
    {κ : List Observation} {efs : List Expr}
    (hno : ∀ (K : NonEmptyEctx) (e' : Expr), e₁ = K.fill e' → ∃ v, e' = .val v)
    (h : PrimStep e₁ σ₁ κ e₂ σ₂ efs) : HeadStep e₁ σ₁ κ e₂ σ₂ efs := by
  rcases primStep_iff.mp h with ⟨K, e₁', e₂', heq, rfl, hhead⟩
  cases K with
  | hole => exact heq ▸ hhead
  | cons K' =>
    obtain ⟨v, hv⟩ := hno K' e₁' heq
    exact absurd hv (headStep_ne_val hhead v)

/-- Pure deterministic head-step WP rule: if `e₁` steps deterministically to `e₂` without
changing state or forking threads, then `▷ wp E e₂ Φ ⊢ wp E e₁ Φ`. -/
public theorem wp_lift_pure_det_headStep (E : Mask) {e₁ e₂ : Expr} (hne : toVal e₁ = none)
    (hstep : ∀ σ, HeadStep e₁ σ [] e₂ σ [])
    (hdet : ∀ σ κ e₂' σ₂ efs, PrimStep e₁ σ κ e₂' σ₂ efs →
      κ = [] ∧ e₂' = e₂ ∧ σ₂ = σ ∧ efs = [])
    (Φ : Val → IProp) :
    Entails (iLater (wp E e₂ Φ)) (wp E e₁ Φ) := by
  refine entails_trans ?_ (wp_lift_step_same_mask E hne Φ)
  refine forall_intro fun σ₁ => wand_intro ?_
  refine entails_trans (fupd_intro ∅ _) (fupd_mono ∅ ∅ ?_)
  refine entails_trans (pure_sep_intro (reducible_iff.mpr
    ⟨[], e₂, σ₁, [], primStep_of_headStep (hstep σ₁)⟩)) (sep_mono (entails_refl _) ?_)
  refine forall_intro fun κ => forall_intro fun e₂' => forall_intro fun σ₂ =>
    forall_intro fun efs => wand_intro ?_
  refine entails_trans (sep_comm_entails _ _) ?_
  refine pure_elim fun hprim => ?_
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet σ₁ κ e₂' σ₂ efs hprim
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
  refine entails_trans (fupd_intro ∅ _) (fupd_mono ∅ ∅ ?_)
  refine entails_trans (sep_comm_entails _ _) ?_
  rw [bigSepL_nil]
  exact sep_mono (entails_refl _) (sep_true_right_intro _)

/-- Shared lifting helper discharging the `PrimStep`-to-`HeadStep` elimination boilerplate for
single-redex expressions inside `wp_lift_step_same_mask`. -/
private theorem wp_step_of_headStep {E : Mask} {e₁ : Expr} {σ₁ : State} {R : IProp}
    {Φ : Val → IProp} (hred : Reducible e₁ σ₁)
    (hno : ∀ (K : NonEmptyEctx) (e' : Expr), e₁ = K.fill e' → ∃ w, e' = .val w)
    (hstep : ∀ κ e₂ σ₂ efs, HeadStep e₁ σ₁ κ e₂ σ₂ efs →
      Entails R (iLater (fupd ∅ ∅ (iSep (stateInterp σ₂)
        (iSep (wp E e₂ Φ) (bigSepL (fun ef => wp Set.univ ef fun _ => iTrue) efs)))))) :
    Entails R
      (fupd ∅ ∅ (iSep (iPure (Reducible e₁ σ₁))
        (iForall fun κ => iForall fun e₂ => iForall fun σ₂ => iForall fun efs =>
          iWand (iPure (PrimStep e₁ σ₁ κ e₂ σ₂ efs))
            (iLater (fupd ∅ ∅ (iSep (stateInterp σ₂)
              (iSep (wp E e₂ Φ) (bigSepL (fun ef => wp Set.univ ef fun _ => iTrue) efs)))))))) := by
  refine entails_trans (fupd_intro ∅ _) (fupd_mono ∅ ∅ ?_)
  refine entails_trans (pure_sep_intro hred) (sep_mono (entails_refl _) ?_)
  refine forall_intro fun κ => forall_intro fun e₂ => forall_intro fun σ₂ =>
    forall_intro fun efs => wand_intro ?_
  refine entails_trans (sep_comm_entails _ _) ?_
  refine pure_elim fun hprim => ?_
  exact hstep κ e₂ σ₂ efs (headStep_of_primStep_noSubRedex hno hprim)

/-! ### Lemma 3: Weakest precondition of `Burn` (Section 3.1.1) -/

/-- Lemma 3 (Weakest precondition of `Burn`, Section 3.1.1, `arXiv:2212.14126`):
`0 ≤ n → cp' < cp → ◯ [cp] ∗ ▷ (◯ [n · cp'] -∗ wp E e Φ) ⊢ wp E (Burn e cp #n cp') Φ`. -/
public theorem wp_burn (E : Mask) (e : Expr) {cp cp' : CP} {n : ℤ}
    (hn : 0 ≤ n) (hlt : cp' < cp) (Φ : Val → IProp) :
    Entails
      (iSep (ownCPFrag ({cp} : Multiset CP))
        (iLater (iWand (ownCPFrag (Multiset.replicate n.toNat cp')) (wp E e Φ))))
      (wp E (.burn e cp (.val (intV n)) cp') Φ) := by
  have hno : ∀ (K : NonEmptyEctx) (e' : Expr),
      Expr.burn e cp (.val (intV n)) cp' = K.fill e' → ∃ v, e' = .val v := by
    intro K e' heq
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    rename_i a c K' c'
    obtain ⟨_, _, hval, _⟩ := Expr.burn.inj heq
    exact ⟨_, ((Ectx.fill_eq_val_iff K' e' (intV n)).mp hval.symm).2⟩
  refine entails_trans ?_ (wp_lift_step_same_mask E rfl Φ)
  refine forall_intro fun σ₁ => wand_intro ?_
  unfold stateInterp
  -- Rearrange `(◯ {cp} ∗ ▷ K) ∗ (●_heap σ₁.heap ∗ ●_CP σ₁.callPerms)` to inspect `●_CP ∗ ◯ {cp}`.
  refine entails_trans (sep_mono (sep_comm_entails _ _) (entails_refl _)) ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (entails_refl _)
    (entails_trans (sep_assoc_right _ _ _)
      (entails_trans (sep_mono (sep_comm_entails _ _) (entails_refl _))
        (entails_trans (sep_assoc_left _ _ _)
          (sep_mono (entails_refl _) (sep_comm_entails _ _)))))) ?_
  refine entails_trans (sep_assoc_right _ _ _) ?_
  -- Now state is `(▷ K ∗ ●_heap σ₁.heap) ∗ (●_CP σ₁.callPerms ∗ ◯ {cp})`.
  refine pure_extract (entails_trans (sep_elim_r _ _)
    (ownCP_auth_frag_valid σ₁.callPerms {cp})) fun hle => ?_
  have hmem : cp ∈ σ₁.callPerms := Multiset.singleton_le.mp hle
  have hred : Reducible (.burn e cp (.val (intV n)) cp') σ₁ :=
    reducible_iff.mpr ⟨[], e, σ₁.burnCallPerm cp n.toNat cp', [],
      primStep_of_headStep (HeadStep.burnS e σ₁ hmem hlt hn)⟩
  refine wp_step_of_headStep hred hno fun κ e₂ σ₂ efs hhead => ?_
  cases hhead with
  | burnS =>
    -- Move everything under `▷` alongside `▷ K`.
    refine entails_trans (sep_assoc_left _ _ _) ?_
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
    -- Update `●_CP σ₁.callPerms ∗ ◯ {cp}` to `●_CP (burn ...) ∗ ◯ (replicate n.toNat cp')`.
    have hupd : Entails
        (iSep (ownCPAuth σ₁.callPerms) (ownCPFrag ({cp} : Multiset CP)))
        (fupd ∅ ∅ (iSep (ownCPAuth (σ₁.burnCallPerm cp n.toNat cp').callPerms)
          (ownCPFrag (Multiset.replicate n.toNat cp')))) := by
      refine entails_trans (own_op_equiv _ _).mpr ?_
      rw [← HeapLangRes.ofCP_op]
      refine entails_trans (fupd_own_update ∅
        (HeapLangRes.frameUpdate_ofCP (Auth.multiset_update_burn σ₁.callPerms cp cp' n.toNat))) ?_
      refine fupd_mono ∅ ∅ ?_
      rw [HeapLangRes.ofCP_op, State.burnCallPerm_callPerms]
      exact (own_op_equiv _ _).mp
    refine entails_trans (sep_mono (entails_refl _) (sep_mono (entails_refl _) hupd)) ?_
    refine entails_trans (sep_mono (entails_refl _) (fupd_frame_l ∅ ∅ _ _)) ?_
    refine entails_trans (fupd_frame_l ∅ ∅ _ _) (fupd_mono ∅ ∅ ?_)
    -- Reassemble `stateInterp (burn ...) ∗ wp E e Φ ∗ iTrue`.
    refine entails_trans (sep_mono (entails_refl _) (sep_assoc_right _ _ _)) ?_
    refine entails_trans (sep_comm_entails _ _) ?_
    refine entails_trans (sep_assoc_left _ _ _) ?_
    rw [stateInterp_eq, State.burnCallPerm_heap]
    refine sep_mono (entails_refl _) ?_
    refine entails_trans (sep_comm_entails _ _) ?_
    rw [bigSepL_nil]
    exact entails_trans (wand_elim_l _ _) (sep_true_right_intro _)

/-- Wand-form corollary of Lemma 3 matching the exact implication/wand notation of Section 3.1.1. -/
public theorem wp_burn_wand (E : Mask) (e : Expr) {cp cp' : CP} {n : ℤ}
    (hn : 0 ≤ n) (hlt : cp' < cp) (Φ : Val → IProp) :
    ValidIProp (iWand
      (iSep (ownCPFrag ({cp} : Multiset CP))
        (iLater (iWand (ownCPFrag (Multiset.replicate n.toNat cp')) (wp E e Φ))))
      (wp E (.burn e cp (.val (intV n)) cp') Φ)) :=
  wand_intro (entails_trans (sep_true_left_elim _) (wp_burn E e hn hlt Φ))

/-! ### Pure HeapLang^< WP rules -/

/-- Recursive function evaluation `rec f(x) = e ↦ Val (recV f x e)`. -/
public theorem wp_rec (E : Mask) (f x : Binder) (e : Expr) (Φ : Val → IProp) :
    Entails (iLater (Φ (.recV f x e))) (wp E (.recE f x e) Φ) := by
  refine entails_trans (later_mono (wp_val E (.recV f x e) Φ)) ?_
  refine wp_lift_pure_det_headStep E rfl (fun σ => HeadStep.recS f x e σ)
    (fun σ κ e₂ σ₂ efs h => ?_) Φ
  have hhead := headStep_of_primStep_noSubRedex
    (fun K _ heq => by cases K <;> simp [NonEmptyEctx.fill] at heq) h
  cases hhead; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Helper reducing `val v = K.fill e'` to `∃ w, e' = .val w`. -/
private theorem exists_val_of_val_eq_fill {K : Ectx} {e' : Expr} {v : Val}
    (h : Expr.val v = K.fill e') : ∃ w, e' = .val w :=
  ⟨v, ((Ectx.fill_eq_val_iff K e' v).mp h.symm).2⟩

/-- Lifting rule for pure deterministic head steps with no sub-redexes. -/
private theorem wp_pure_headStep (E : Mask) {e₁ e₂ : Expr} (hval : toVal e₁ = none)
    (hstep : ∀ σ, HeadStep e₁ σ [] e₂ σ [])
    (hno : ∀ (K : NonEmptyEctx) (e' : Expr), e₁ = K.fill e' → ∃ w, e' = .val w)
    (hdet : ∀ σ κ e₂' σ₂ efs, HeadStep e₁ σ κ e₂' σ₂ efs →
      κ = [] ∧ e₂' = e₂ ∧ σ₂ = σ ∧ efs = [])
    (Φ : Val → IProp) : Entails (iLater (wp E e₂ Φ)) (wp E e₁ Φ) :=
  wp_lift_pure_det_headStep E hval hstep
    (fun σ κ e₂' σ₂ efs h => hdet σ κ e₂' σ₂ efs (headStep_of_primStep_noSubRedex hno h)) Φ

/-- Beta reduction `(recV f x e) v ↦ subst' f (recV f x e) (subst' x v e)`. -/
public theorem wp_beta (E : Mask) (f x : Binder) (e : Expr) (v : Val) (Φ : Val → IProp) :
    Entails (iLater (wp E (subst' f (.recV f x e) (subst' x v e)) Φ))
      (wp E (.app (.val (.recV f x e)) (.val v)) Φ) := by
  refine wp_pure_headStep E rfl (fun σ => HeadStep.betaS f x e v σ) (fun K e' heq => by
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    · exact exists_val_of_val_eq_fill (Expr.app.inj heq).2
    · exact exists_val_of_val_eq_fill (Expr.app.inj heq).1)
    (fun _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl⟩) Φ

/-- Unary operation evaluation. -/
public theorem wp_unOp (E : Mask) {op : UnOp} {v w : Val} (heval : unOpEval op v = some w)
    (Φ : Val → IProp) : Entails (iLater (Φ w)) (wp E (.unOp op (.val v)) Φ) := by
  refine entails_trans (later_mono (wp_val E w Φ)) ?_
  refine wp_pure_headStep E rfl (fun σ => HeadStep.unOpS σ heval) (fun K e' heq => by
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    exact exists_val_of_val_eq_fill (Expr.unOp.inj heq).2)
    (fun _ _ _ _ _ h => by
      cases h with | unOpS _ h' => rw [heval] at h'; cases h'; exact ⟨rfl, rfl, rfl, rfl⟩) Φ

/-- Binary operation evaluation. -/
public theorem wp_binOp (E : Mask) {op : BinOp} {v₁ v₂ w : Val}
    (heval : binOpEval op v₁ v₂ = some w) (Φ : Val → IProp) :
    Entails (iLater (Φ w)) (wp E (.binOp op (.val v₁) (.val v₂)) Φ) := by
  refine entails_trans (later_mono (wp_val E w Φ)) ?_
  refine wp_pure_headStep E rfl (fun σ => HeadStep.binOpS σ heval) (fun K e' heq => by
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    · exact exists_val_of_val_eq_fill (Expr.binOp.inj heq).2.2
    · exact exists_val_of_val_eq_fill (Expr.binOp.inj heq).2.1)
    (fun _ _ _ _ _ h => by
      cases h with | binOpS _ h' => rw [heval] at h'; cases h'; exact ⟨rfl, rfl, rfl, rfl⟩) Φ

/-- Conditional true branch. -/
public theorem wp_ite_true (E : Mask) (e₁ e₂ : Expr) (Φ : Val → IProp) :
    Entails (iLater (wp E e₁ Φ)) (wp E (.ite (.val (boolV true)) e₁ e₂) Φ) := by
  refine wp_pure_headStep E rfl (fun σ => HeadStep.iteTrueS e₁ e₂ σ) (fun K e' heq => by
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    exact exists_val_of_val_eq_fill (Expr.ite.inj heq).1)
    (fun _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl⟩) Φ

/-- Conditional false branch. -/
public theorem wp_ite_false (E : Mask) (e₁ e₂ : Expr) (Φ : Val → IProp) :
    Entails (iLater (wp E e₂ Φ)) (wp E (.ite (.val (boolV false)) e₁ e₂) Φ) := by
  refine wp_pure_headStep E rfl (fun σ => HeadStep.iteFalseS e₁ e₂ σ) (fun K e' heq => by
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    exact exists_val_of_val_eq_fill (Expr.ite.inj heq).1)
    (fun _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl⟩) Φ

/-- Pair construction. -/
public theorem wp_pair (E : Mask) (v₁ v₂ : Val) (Φ : Val → IProp) :
    Entails (iLater (Φ (.pairV v₁ v₂))) (wp E (.pair (.val v₁) (.val v₂)) Φ) := by
  refine entails_trans (later_mono (wp_val E (.pairV v₁ v₂) Φ)) ?_
  refine wp_pure_headStep E rfl (fun σ => HeadStep.pairS v₁ v₂ σ) (fun K e' heq => by
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    · exact exists_val_of_val_eq_fill (Expr.pair.inj heq).2
    · exact exists_val_of_val_eq_fill (Expr.pair.inj heq).1)
    (fun _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl⟩) Φ

/-- First projection. -/
public theorem wp_fst (E : Mask) (v₁ v₂ : Val) (Φ : Val → IProp) :
    Entails (iLater (Φ v₁)) (wp E (.fst (.val (.pairV v₁ v₂))) Φ) := by
  refine entails_trans (later_mono (wp_val E v₁ Φ)) ?_
  refine wp_lift_pure_det_headStep E rfl (fun σ => HeadStep.fstS v₁ v₂ σ)
    (fun σ κ e₂ σ₂ efs h => ?_) Φ
  have hhead := headStep_of_primStep_noSubRedex (fun K e' heq => by
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp (Expr.fst.inj heq).symm).2⟩) h
  cases hhead; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Second projection. -/
public theorem wp_snd (E : Mask) (v₁ v₂ : Val) (Φ : Val → IProp) :
    Entails (iLater (Φ v₂)) (wp E (.snd (.val (.pairV v₁ v₂))) Φ) := by
  refine entails_trans (later_mono (wp_val E v₂ Φ)) ?_
  refine wp_lift_pure_det_headStep E rfl (fun σ => HeadStep.sndS v₁ v₂ σ)
    (fun σ κ e₂ σ₂ efs h => ?_) Φ
  have hhead := headStep_of_primStep_noSubRedex (fun K e' heq => by
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp (Expr.snd.inj heq).symm).2⟩) h
  cases hhead; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Left injection construction. -/
public theorem wp_injL (E : Mask) (v : Val) (Φ : Val → IProp) :
    Entails (iLater (Φ (.injLV v))) (wp E (.injL (.val v)) Φ) := by
  refine entails_trans (later_mono (wp_val E (.injLV v) Φ)) ?_
  refine wp_lift_pure_det_headStep E rfl (fun σ => HeadStep.injLS v σ)
    (fun σ κ e₂ σ₂ efs h => ?_) Φ
  have hhead := headStep_of_primStep_noSubRedex (fun K e' heq => by
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp (Expr.injL.inj heq).symm).2⟩) h
  cases hhead; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Right injection construction. -/
public theorem wp_injR (E : Mask) (v : Val) (Φ : Val → IProp) :
    Entails (iLater (Φ (.injRV v))) (wp E (.injR (.val v)) Φ) := by
  refine entails_trans (later_mono (wp_val E (.injRV v) Φ)) ?_
  refine wp_lift_pure_det_headStep E rfl (fun σ => HeadStep.injRS v σ)
    (fun σ κ e₂ σ₂ efs h => ?_) Φ
  have hhead := headStep_of_primStep_noSubRedex (fun K e' heq => by
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp (Expr.injR.inj heq).symm).2⟩) h
  cases hhead; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Sum elimination on `Inl v`. -/
public theorem wp_case_inl (E : Mask) (v : Val) (e₁ e₂ : Expr) (Φ : Val → IProp) :
    Entails (iLater (wp E (.app e₁ (.val v)) Φ)) (wp E (.case (.val (.injLV v)) e₁ e₂) Φ) := by
  refine wp_lift_pure_det_headStep E rfl (fun σ => HeadStep.caseLS v e₁ e₂ σ)
    (fun σ κ e₂' σ₂ efs h => ?_) Φ
  have hhead := headStep_of_primStep_noSubRedex (fun K e' heq => by
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    obtain ⟨h1, _, _⟩ := Expr.case.inj heq
    exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h1.symm).2⟩) h
  cases hhead; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Sum elimination on `Inr v`. -/
public theorem wp_case_inr (E : Mask) (v : Val) (e₁ e₂ : Expr) (Φ : Val → IProp) :
    Entails (iLater (wp E (.app e₂ (.val v)) Φ)) (wp E (.case (.val (.injRV v)) e₁ e₂) Φ) := by
  refine wp_lift_pure_det_headStep E rfl (fun σ => HeadStep.caseRS v e₁ e₂ σ)
    (fun σ κ e₂' σ₂ efs h => ?_) Φ
  have hhead := headStep_of_primStep_noSubRedex (fun K e' heq => by
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    obtain ⟨h1, _, _⟩ := Expr.case.inj heq
    exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h1.symm).2⟩) h
  cases hhead; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Derived rule for evaluating a let-binding whose bound expression is already a value. -/
public theorem wp_let_val (E : Mask) (x : String) (v : Val) (e₂ : Expr) (Φ : Val → IProp) :
    Entails (iLater (iLater (wp E (subst x v e₂) Φ))) (wp E (letE x (.val v) e₂) Φ) := by
  have hfill : letE x (.val v) e₂ = (Ectx.cons (.appL .hole v)).fill (lamE (.named x) e₂) := rfl
  rw [hfill]
  refine entails_trans ?_ (wp_bind E (.cons (.appL .hole v)) (lamE (.named x) e₂) Φ)
  refine entails_trans ?_ (wp_rec E .anon (.named x) e₂ _)
  exact later_mono (wp_beta E .anon (.named x) e₂ v Φ)

/-- Derived rule for sequential composition after a value. -/
public theorem wp_seq_val (E : Mask) (v : Val) (e₂ : Expr) (Φ : Val → IProp) :
    Entails (iLater (iLater (wp E e₂ Φ))) (wp E (seqE (.val v) e₂) Φ) := by
  have hfill : seqE (.val v) e₂ = (Ectx.cons (.appL .hole v)).fill (lamE .anon e₂) := rfl
  rw [hfill]
  refine entails_trans ?_ (wp_bind E (.cons (.appL .hole v)) (lamE .anon e₂) Φ)
  refine entails_trans ?_ (wp_rec E .anon .anon e₂ _)
  exact later_mono (wp_beta E .anon .anon e₂ v Φ)

/-! ### Atomicity witnesses and impure HeapLang^< WP rules -/

/-- `AtomicBlock e` is always atomic (every primitive step produces a value). -/
public theorem isAtomic_atomicBlock (e : Expr) : IsAtomic (.atomicBlock e) := by
  intro σ₁ κ e₂ σ₂ efs hprim
  have hhead := headStep_of_primStep_noSubRedex
    (fun K _ heq => by cases K <;> simp [NonEmptyEctx.fill] at heq) hprim
  cases hhead
  rfl

/-- `Load (Val (locV l))` is atomic. -/
public theorem isAtomic_load (l : Loc) : IsAtomic (.load (.val (locV l))) := by
  intro σ₁ κ e₂ σ₂ efs hprim
  have hhead := headStep_of_primStep_noSubRedex (fun K e' heq => by
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp (Expr.load.inj heq).symm).2⟩) hprim
  cases hhead
  rfl

/-- `Store (Val (locV l)) (Val w)` is atomic. -/
public theorem isAtomic_store (l : Loc) (w : Val) : IsAtomic (.store (.val (locV l)) (.val w)) := by
  intro σ₁ κ e₂ σ₂ efs hprim
  have hhead := headStep_of_primStep_noSubRedex (fun K e' heq => by
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    · obtain ⟨_, h2⟩ := Expr.store.inj heq
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h2.symm).2⟩
    · obtain ⟨h1, _⟩ := Expr.store.inj heq
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h1.symm).2⟩) hprim
  cases hhead
  rfl

/-- `CmpXchg (Val (locV l)) (Val w₁) (Val w₂)` is atomic. -/
public theorem isAtomic_cmpXchg (l : Loc) (w₁ w₂ : Val) :
    IsAtomic (.cmpXchg (.val (locV l)) (.val w₁) (.val w₂)) := by
  intro σ₁ κ e₂ σ₂ efs hprim
  have hhead := headStep_of_primStep_noSubRedex (fun K e' heq => by
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    · obtain ⟨_, _, h3⟩ := Expr.cmpXchg.inj heq
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h3.symm).2⟩
    · obtain ⟨_, h2, _⟩ := Expr.cmpXchg.inj heq
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h2.symm).2⟩
    · obtain ⟨h1, _, _⟩ := Expr.cmpXchg.inj heq
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h1.symm).2⟩) hprim
  cases hhead <;> rfl

/-- `ref (Val v)` is atomic. -/
public theorem isAtomic_ref (v : Val) : IsAtomic (refE (.val v)) := by
  intro σ₁ κ e₂ σ₂ efs hprim
  have hhead := headStep_of_primStep_noSubRedex (fun K e' heq => by
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    · obtain ⟨_, h2⟩ := Expr.alloc.inj heq
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h2.symm).2⟩
    · obtain ⟨h1, _⟩ := Expr.alloc.inj heq
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h1.symm).2⟩) hprim
  cases hhead
  rfl

/-- `Fork e` is atomic. -/
public theorem isAtomic_fork (e : Expr) : IsAtomic (.fork e) := by
  intro σ₁ κ e₂ σ₂ efs hprim
  have hhead := headStep_of_primStep_noSubRedex
    (fun K _ heq => by cases K <;> simp [NonEmptyEctx.fill] at heq) hprim
  cases hhead
  rfl

/-- Single-cell allocation rule: `▷ (∀ l, l ↦ v -∗ Φ (locV l)) ⊢ wp E (ref (Val v)) Φ`. -/
public theorem wp_alloc_one (E : Mask) (v : Val) (Φ : Val → IProp) :
    Entails (iLater (iForall fun l => iWand (pointsTo l v) (Φ (locV l))))
      (wp E (refE (.val v)) Φ) := by
  have hno : ∀ (K : NonEmptyEctx) (e' : Expr), refE (.val v) = K.fill e' → ∃ w, e' = .val w := by
    intro K e' heq
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    · obtain ⟨_, h2⟩ := Expr.alloc.inj heq
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h2.symm).2⟩
    · obtain ⟨h1, _⟩ := Expr.alloc.inj heq
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h1.symm).2⟩
  refine entails_trans ?_ (wp_lift_step_same_mask E rfl Φ)
  refine forall_intro fun σ₁ => wand_intro ?_
  obtain ⟨l₀, hl₀⟩ := Heap.exists_fresh_range σ₁.heap 1
  have hred : Reducible (refE (.val v)) σ₁ :=
    reducible_iff.mpr ⟨[], .val (locV l₀), { σ₁ with heap := σ₁.heap.insertRange l₀ 1 v }, [],
      primStep_of_headStep (HeadStep.allocS σ₁ (by omega) hl₀)⟩
  refine wp_step_of_headStep hred hno fun κ e₂ σ₂ efs hhead => ?_
  cases hhead with
  | @allocS _ _ l _ _ hfresh =>
    have hfresh0 : σ₁.heap.lookup l = none := by
      have h0 := hfresh 0 (le_refl 0) (by omega)
      simpa using h0
    have h1eq : (1 : ℤ).toNat = 1 := rfl
    rw [h1eq, HeapFrag.insertRange_one_eq_insert]
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
    have hupd : Entails (ownHeapAuth σ₁.heap)
        (fupd ∅ ∅ (iSep (ownHeapAuth (σ₁.heap.insert l v)) (pointsTo l v))) := by
      have heq : HeapLangRes.ofHeap (Auth.full (.ok σ₁.heap)) =
          HeapLangRes.ofHeap (ResourceAlgebra.op (Auth.full (.ok σ₁.heap))
            (Auth.fragElem (.ok Heap.empty))) := by
        congr 1
        exact (ResourceAlgebra.op_unit _).symm
      change Entails (iOwn (HeapLangRes.ofHeap (Auth.full (.ok σ₁.heap)))) _
      rw [heq]
      refine entails_trans (fupd_own_update ∅
        (HeapLangRes.frameUpdate_ofHeap (HeapFrag.auth_update_alloc_one σ₁.heap l v hfresh0))) ?_
      refine fupd_mono ∅ ∅ ?_
      rw [HeapLangRes.ofHeap_op]
      exact (own_op_equiv _ _).mp
    refine entails_trans (sep_mono (entails_refl _) (sep_mono hupd (entails_refl _))) ?_
    refine entails_trans (sep_mono (entails_refl _) (fupd_frame_r ∅ ∅ _ _)) ?_
    refine entails_trans (fupd_frame_l ∅ ∅ _ _) (fupd_mono ∅ ∅ ?_)
    -- Reassemble `stateInterp (insert l v) ∗ wp E (.val (locV l)) Φ ∗ True`.
    refine entails_trans (sep_mono (entails_refl _) (sep_rotate_right _ _ _)) ?_
    refine entails_trans (sep_comm_entails _ _) ?_
    refine entails_trans (sep_assoc_left _ _ _) ?_
    refine sep_mono (entails_refl _) ?_
    refine entails_trans (sep_comm_entails _ _) ?_
    refine entails_trans (sep_mono (forall_elim _ l) (entails_refl _)) ?_
    rw [bigSepL_nil]
    exact entails_trans (wand_elim_l _ _) (entails_trans (wp_val E (locV l) Φ)
      (sep_true_right_intro _))

/-- Shared helper for heap-accessing single-redex rules (`load`, `store`, `free`, `cmpXchg`). -/
private theorem wp_heap_step {E : Mask} {e₁ : Expr} {l : Loc} {v : Val} {K : IProp}
    {Φ : Val → IProp} (hval : toVal e₁ = none)
    (hno : ∀ (K' : NonEmptyEctx) (e' : Expr), e₁ = K'.fill e' → ∃ u, e' = .val u)
    (hbody : ∀ σ₁ : State, σ₁.heap.lookup l = some v →
      Reducible e₁ σ₁ ∧
      ∀ κ e₂ σ₂ efs, HeadStep e₁ σ₁ κ e₂ σ₂ efs →
        Entails (iSep (iSep (iSep (ownHeapAuth σ₁.heap) (pointsTo l v)) (ownCPAuth σ₁.callPerms)) K)
          (iLater (fupd ∅ ∅ (iSep (stateInterp σ₂)
            (iSep (wp E e₂ Φ) (bigSepL (fun ef => wp Set.univ ef fun _ => iTrue) efs)))))) :
    Entails (iSep (pointsTo l v) K) (wp E e₁ Φ) := by
  refine entails_trans ?_ (wp_lift_step_same_mask E hval Φ)
  refine forall_intro fun σ₁ => wand_intro ?_
  refine entails_trans (sep_group_heap l v K σ₁) ?_
  refine pure_extract (entails_trans (sep_elim_l _ _)
    (entails_trans (sep_elim_l _ _) (ownHeap_pointsTo_valid σ₁.heap l v))) fun hl => ?_
  obtain ⟨hred, hstep⟩ := hbody σ₁ hl
  exact wp_step_of_headStep hred hno hstep

/-- Heap load rule: `l ↦ v ∗ ▷ (l ↦ v -∗ Φ v) ⊢ wp E (!#l) Φ`. -/
public theorem wp_load (E : Mask) (l : Loc) (v : Val) (Φ : Val → IProp) :
    Entails (iSep (pointsTo l v) (iLater (iWand (pointsTo l v) (Φ v))))
      (wp E (.load (.val (locV l))) Φ) := by
  have hno : ∀ (K : NonEmptyEctx) (e' : Expr),
      Expr.load (.val (locV l)) = K.fill e' → ∃ w, e' = .val w := by
    intro K e' heq
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp (Expr.load.inj heq).symm).2⟩
  refine wp_heap_step rfl hno fun σ₁ hl => ⟨reducible_iff.mpr ⟨[], .val v, σ₁, [],
    primStep_of_headStep (HeadStep.loadS σ₁ hl)⟩, fun κ e₂ σ₂ efs hhead => ?_⟩
  cases hhead with
  | loadS _ hl' =>
    rw [hl] at hl'
    cases Option.some.inj hl'
    refine entails_trans (sep_mono (later_intro _) (entails_refl _)) ?_
    refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
    refine entails_trans (fupd_intro ∅ _) (fupd_mono ∅ ∅ ?_)
    refine entails_trans (sep_mono (sep_rotate_right _ _ _) (entails_refl _)) ?_
    refine entails_trans (sep_assoc_left _ _ _) ?_
    refine sep_mono (entails_refl _) ?_
    rw [bigSepL_nil]
    exact entails_trans (wand_elim_r _ _) (entails_trans (wp_val E v Φ) (sep_true_right_intro _))

/-- Heap store rule: `l ↦ v ∗ ▷ (l ↦ w -∗ Φ #()) ⊢ wp E (#l ← w) Φ`. -/
public theorem wp_store (E : Mask) (l : Loc) (v w : Val) (Φ : Val → IProp) :
    Entails (iSep (pointsTo l v) (iLater (iWand (pointsTo l w) (Φ unitV))))
      (wp E (.store (.val (locV l)) (.val w)) Φ) := by
  have hno : ∀ (K : NonEmptyEctx) (e' : Expr),
      Expr.store (.val (locV l)) (.val w) = K.fill e' → ∃ u, e' = .val u := by
    intro K e' heq
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    · obtain ⟨_, h2⟩ := Expr.store.inj heq
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h2.symm).2⟩
    · obtain ⟨h1, _⟩ := Expr.store.inj heq
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h1.symm).2⟩
  refine wp_heap_step rfl hno fun σ₁ hl => ⟨reducible_iff.mpr ⟨[], .val unitV,
    { σ₁ with heap := σ₁.heap.insert l w }, [], primStep_of_headStep (HeadStep.storeS σ₁ hl)⟩,
    fun κ e₂ σ₂ efs hhead => ?_⟩
  cases hhead with
  | storeS =>
    refine entails_trans (sep_mono (later_intro _) (entails_refl _)) ?_
    refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
    have hupd : Entails (iSep (ownHeapAuth σ₁.heap) (pointsTo l v))
        (fupd ∅ ∅ (iSep (ownHeapAuth (σ₁.heap.insert l w)) (pointsTo l w))) := by
      refine entails_trans (own_op_equiv _ _).mpr ?_
      rw [← HeapLangRes.ofHeap_op]
      refine entails_trans (fupd_own_update ∅
        (HeapLangRes.frameUpdate_ofHeap (HeapFrag.auth_update_store σ₁.heap l v w))) ?_
      refine fupd_mono ∅ ∅ ?_
      rw [HeapLangRes.ofHeap_op]
      exact (own_op_equiv _ _).mp
    refine entails_trans (sep_mono (sep_mono hupd (entails_refl _)) (entails_refl _)) ?_
    refine entails_trans (sep_mono (fupd_frame_r ∅ ∅ _ _) (entails_refl _)) ?_
    refine entails_trans (fupd_frame_r ∅ ∅ _ _) (fupd_mono ∅ ∅ ?_)
    refine entails_trans (sep_mono (sep_rotate_right _ _ _) (entails_refl _)) ?_
    refine entails_trans (sep_assoc_left _ _ _) ?_
    refine sep_mono (entails_refl _) ?_
    rw [bigSepL_nil]
    exact entails_trans (wand_elim_r _ _) (entails_trans (wp_val E unitV Φ)
      (sep_true_right_intro _))

/-- Heap deallocation rule: `l ↦ v ∗ ▷ Φ #() ⊢ wp E (Free #l) Φ`. -/
public theorem wp_free (E : Mask) (l : Loc) (v : Val) (Φ : Val → IProp) :
    Entails (iSep (pointsTo l v) (iLater (Φ unitV)))
      (wp E (.free (.val (locV l))) Φ) := by
  have hno : ∀ (K : NonEmptyEctx) (e' : Expr),
      Expr.free (.val (locV l)) = K.fill e' → ∃ u, e' = .val u := by
    intro K e' heq
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq
    exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp (Expr.free.inj heq).symm).2⟩
  refine wp_heap_step rfl hno fun σ₁ hl => ⟨reducible_iff.mpr ⟨[], .val unitV,
    { σ₁ with heap := σ₁.heap.erase l }, [], primStep_of_headStep (HeadStep.freeS σ₁ hl)⟩,
    fun κ e₂ σ₂ efs hhead => ?_⟩
  cases hhead with
  | freeS =>
    refine entails_trans (sep_mono (later_intro _) (entails_refl _)) ?_
    refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
    have hupd : Entails (iSep (ownHeapAuth σ₁.heap) (pointsTo l v))
        (fupd ∅ ∅ (ownHeapAuth (σ₁.heap.erase l))) := by
      refine entails_trans (own_op_equiv _ _).mpr ?_
      rw [← HeapLangRes.ofHeap_op]
      refine entails_trans (fupd_own_update ∅
        (HeapLangRes.frameUpdate_ofHeap (HeapFrag.auth_update_free σ₁.heap l v))) ?_
      refine fupd_mono ∅ ∅ ?_
      have heq : ResourceAlgebra.op (Auth.full (HeapFrag.ok (σ₁.heap.erase l)))
          (Auth.fragElem (HeapFrag.ok Heap.empty)) =
          Auth.full (HeapFrag.ok (σ₁.heap.erase l)) :=
        ResourceAlgebra.op_unit _
      rw [heq]
      exact entails_refl _
    refine entails_trans (sep_mono (sep_mono hupd (entails_refl _)) (entails_refl _)) ?_
    refine entails_trans (sep_mono (fupd_frame_r ∅ ∅ _ _) (entails_refl _)) ?_
    refine entails_trans (fupd_frame_r ∅ ∅ _ _) (fupd_mono ∅ ∅ ?_)
    rw [bigSepL_nil]
    exact sep_mono (entails_refl _) (entails_trans (wp_val E unitV Φ) (sep_true_right_intro _))

/-- Successful `CmpXchg` rule. -/
public theorem wp_cmpXchg_suc (E : Mask) (l : Loc) (v w₁ w₂ : Val)
    (hsafe : valsCompareSafe v w₁) (heq : v = w₁) (Φ : Val → IProp) :
    Entails (iSep (pointsTo l v) (iLater (iWand (pointsTo l w₂) (Φ (.pairV v (boolV true))))))
      (wp E (.cmpXchg (.val (locV l)) (.val w₁) (.val w₂)) Φ) := by
  have hno : ∀ (K : NonEmptyEctx) (e' : Expr),
      Expr.cmpXchg (.val (locV l)) (.val w₁) (.val w₂) = K.fill e' → ∃ u, e' = .val u := by
    intro K e' heq'
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq'
    · obtain ⟨_, _, h3⟩ := Expr.cmpXchg.inj heq'
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h3.symm).2⟩
    · obtain ⟨_, h2, _⟩ := Expr.cmpXchg.inj heq'
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h2.symm).2⟩
    · obtain ⟨h1, _, _⟩ := Expr.cmpXchg.inj heq'
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h1.symm).2⟩
  refine wp_heap_step rfl hno fun σ₁ hl => ⟨reducible_iff.mpr ⟨[], .val (.pairV v (boolV true)),
    { σ₁ with heap := σ₁.heap.insert l w₂ }, [],
    primStep_of_headStep (HeadStep.cmpXchgTrueS σ₁ hl hsafe heq)⟩,
    fun κ e₂ σ₂ efs hhead => ?_⟩
  cases hhead with
  | cmpXchgTrueS _ hl' _ _ =>
    rw [hl] at hl'
    cases Option.some.inj hl'
    refine entails_trans (sep_mono (later_intro _) (entails_refl _)) ?_
    refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
    have hupd : Entails (iSep (ownHeapAuth σ₁.heap) (pointsTo l v))
        (fupd ∅ ∅ (iSep (ownHeapAuth (σ₁.heap.insert l w₂)) (pointsTo l w₂))) := by
      refine entails_trans (own_op_equiv _ _).mpr ?_
      rw [← HeapLangRes.ofHeap_op]
      refine entails_trans (fupd_own_update ∅
        (HeapLangRes.frameUpdate_ofHeap (HeapFrag.auth_update_store σ₁.heap l v w₂))) ?_
      refine fupd_mono ∅ ∅ ?_
      rw [HeapLangRes.ofHeap_op]
      exact (own_op_equiv _ _).mp
    refine entails_trans (sep_mono (sep_mono hupd (entails_refl _)) (entails_refl _)) ?_
    refine entails_trans (sep_mono (fupd_frame_r ∅ ∅ _ _) (entails_refl _)) ?_
    refine entails_trans (fupd_frame_r ∅ ∅ _ _) (fupd_mono ∅ ∅ ?_)
    refine entails_trans (sep_mono (sep_rotate_right _ _ _) (entails_refl _)) ?_
    refine entails_trans (sep_assoc_left _ _ _) ?_
    refine sep_mono (entails_refl _) ?_
    rw [bigSepL_nil]
    exact entails_trans (wand_elim_r _ _)
      (entails_trans (wp_val E (.pairV v (boolV true)) Φ) (sep_true_right_intro _))
  | cmpXchgFalseS _ hl' _ hne =>
    rw [hl] at hl'
    cases Option.some.inj hl'
    exact absurd heq hne

/-- Failing `CmpXchg` rule. -/
public theorem wp_cmpXchg_fail (E : Mask) (l : Loc) (v w₁ w₂ : Val)
    (hsafe : valsCompareSafe v w₁) (hne : v ≠ w₁) (Φ : Val → IProp) :
    Entails (iSep (pointsTo l v) (iLater (iWand (pointsTo l v) (Φ (.pairV v (boolV false))))))
      (wp E (.cmpXchg (.val (locV l)) (.val w₁) (.val w₂)) Φ) := by
  have hno : ∀ (K : NonEmptyEctx) (e' : Expr),
      Expr.cmpXchg (.val (locV l)) (.val w₁) (.val w₂) = K.fill e' → ∃ u, e' = .val u := by
    intro K e' heq'
    cases K <;> simp only [NonEmptyEctx.fill, reduceCtorEq] at heq'
    · obtain ⟨_, _, h3⟩ := Expr.cmpXchg.inj heq'
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h3.symm).2⟩
    · obtain ⟨_, h2, _⟩ := Expr.cmpXchg.inj heq'
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h2.symm).2⟩
    · obtain ⟨h1, _, _⟩ := Expr.cmpXchg.inj heq'
      exact ⟨_, ((Ectx.fill_eq_val_iff _ _ _).mp h1.symm).2⟩
  refine wp_heap_step rfl hno fun σ₁ hl => ⟨reducible_iff.mpr ⟨[], .val (.pairV v (boolV false)),
    σ₁, [], primStep_of_headStep (HeadStep.cmpXchgFalseS σ₁ hl hsafe hne)⟩,
    fun κ e₂ σ₂ efs hhead => ?_⟩
  cases hhead with
  | cmpXchgTrueS _ hl' _ heq =>
    rw [hl] at hl'
    cases Option.some.inj hl'
    exact absurd heq hne
  | cmpXchgFalseS _ hl' _ _ =>
    rw [hl] at hl'
    cases Option.some.inj hl'
    refine entails_trans (sep_mono (later_intro _) (entails_refl _)) ?_
    refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
    refine entails_trans (fupd_intro ∅ _) (fupd_mono ∅ ∅ ?_)
    refine entails_trans (sep_mono (sep_rotate_right _ _ _) (entails_refl _)) ?_
    refine entails_trans (sep_assoc_left _ _ _) ?_
    refine sep_mono (entails_refl _) ?_
    rw [bigSepL_nil]
    exact entails_trans (wand_elim_r _ _)
      (entails_trans (wp_val E (.pairV v (boolV false)) Φ) (sep_true_right_intro _))

/-- Thread fork rule: `▷ Φ #() ∗ ▷ wp Set.univ e (fun _ => True) ⊢ wp E (Fork e) Φ`. -/
public theorem wp_fork (E : Mask) (e : Expr) (Φ : Val → IProp) :
    Entails (iSep (iLater (Φ unitV)) (iLater (wp Set.univ e fun _ => iTrue)))
      (wp E (.fork e) Φ) := by
  have hno : ∀ (K : NonEmptyEctx) (e' : Expr), Expr.fork e = K.fill e' → ∃ u, e' = .val u := by
    intro K _ heq; cases K <;> simp [NonEmptyEctx.fill] at heq
  refine entails_trans ?_ (wp_lift_step_same_mask E rfl Φ)
  refine forall_intro fun σ₁ => wand_intro ?_
  have hred : Reducible (.fork e) σ₁ :=
    reducible_iff.mpr ⟨[], .val unitV, σ₁, [e], primStep_of_headStep (HeadStep.forkS e σ₁)⟩
  refine wp_step_of_headStep hred hno fun κ e₂ σ₂ efs hhead => ?_
  cases hhead with
  | forkS =>
    refine entails_trans (sep_mono (later_sep_equiv _ _).mpr (later_intro _)) ?_
    refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
    refine entails_trans (fupd_intro ∅ _) (fupd_mono ∅ ∅ ?_)
    refine entails_trans (sep_comm_entails _ _) ?_
    refine sep_mono (entails_refl _) ?_
    rw [bigSepL_cons, bigSepL_nil]
    exact sep_mono (wp_val E unitV Φ) (sep_true_right_intro _)

/-- General `AtomicBlock` reasoning rule via `wp_lift_atomic_step` and `bigStep_deterministic`
(Section 3.2): given a precondition `R` that, together with `stateInterp σ₁`, determines a
`BigStep e σ₁ v σ₂` derivation and updates `R ∗ stateInterp σ₁` into `stateInterp σ₂ ∗ Φ v`,
we obtain `R ⊢ wp E (AtomicBlock e) Φ`. -/
public theorem wp_atomicBlock (E : Mask) (e : Expr) (R : IProp) (Φ : Val → IProp)
    (hbig : ∀ σ₁ : State,
      Entails (iSep R (stateInterp σ₁))
        (iExists fun v => iExists fun σ₂ =>
          iSep (iPure (BigStep e σ₁ v σ₂))
            (iLater (fupd ∅ ∅ (iSep (stateInterp σ₂) (Φ v)))))) :
    Entails R (wp E (.atomicBlock e) Φ) := by
  have hno : ∀ (K : NonEmptyEctx) (e' : Expr),
      Expr.atomicBlock e = K.fill e' → ∃ u, e' = .val u := by
    intro K _ heq; cases K <;> simp [NonEmptyEctx.fill] at heq
  refine entails_trans ?_ (wp_lift_step_same_mask E rfl Φ)
  refine forall_intro fun σ₁ => wand_intro ?_
  refine entails_trans (hbig σ₁) ?_
  refine exists_elim fun v => exists_elim fun σ₂ => ?_
  refine pure_elim fun hstep => ?_
  have hred : Reducible (.atomicBlock e) σ₁ :=
    reducible_iff.mpr ⟨[], .val v, σ₂, [], primStep_of_headStep (HeadStep.atomicBlockS hstep)⟩
  refine wp_step_of_headStep hred hno fun κ e₂ σ₂' efs hhead => ?_
  cases hhead with
  | atomicBlockS hstep' =>
    obtain ⟨rfl, rfl⟩ := bigStep_deterministic hstep hstep'
    refine later_mono (fupd_mono ∅ ∅ ?_)
    rw [bigSepL_nil]
    exact sep_mono (entails_refl _) (entails_trans (wp_val E v Φ) (sep_true_right_intro _))

end Papers.arxiv_2212_14126
