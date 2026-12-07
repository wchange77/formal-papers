module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wannes Tas, Bart Jacobs, "Towards verifying
   unsafe Rust programs against Rust's pointer-aliasing restrictions", arXiv:2603.28326,
   https://arxiv.org/abs/2603.28326. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2603_28326.Transitions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Qify

/-!
# Operational Aliasing Semantics and Soundness of the `λ_PA` Program Logic

Defines ghost borrow-ending steps (`GhostStep`, `GhostSteps`) and the big-step
pointer-aliasing-safe operational semantics (`Eval`) of `λ_PA`, establishes inversion lemmas
and well-formedness preservation (`eval_wf`), and proves soundness of view shifts
(`viewShift_sound`) and Hoare triples (`hoare_sound`, `hoare_empty_safe`).

## Main definitions

- `GhostStep`, `GhostSteps`: single and multi-step borrow-ending ghost transitions.
- `Eval`: big-step pointer-aliasing-safe operational semantics of `λ_PA`.

## Main results

- `ghostStep_wf`, `ghostSteps_wf`, `eval_wf`: well-formedness preservation.
- `ghostSteps_preserve_addr_without_borrows`: addresses without active borrows cannot gain
  borrows or change pointer permissions under ghost steps.
- `viewShift_sound`: soundness of all view-shift rules (`VS-subset`, `VS-transitive`,
  `VS-frame`, `reference-end`).
- `hoare_sound`, `hoare_empty_safe`: full soundness of the `λ_PA` program logic.
-/

public section

namespace Papers.arxiv_2603_28326

open scoped Papers.arxiv_2603_28326

/-- Single borrow-ending ghost transition in the aliasing machine. -/
inductive GhostStep : MachineState → MachineState → Prop
  | endBorrow {σ : MachineState} {p' p : Pointer} {q : ℚ≥0}
      (hq : 0 < q) (hperm : q ≤ σ.perm p') (hbor : q ≤ σ.borrows (p', p)) :
      GhostStep σ (σ.endBorrow p' p q)

/-- Reflexive-transitive closure of borrow-ending ghost steps. -/
abbrev GhostSteps : MachineState → MachineState → Prop :=
  Relation.ReflTransGen GhostStep

/-- Single ghost step preserves well-formedness. -/
theorem ghostStep_wf {σ σ' : MachineState} (hσ : σ.WF) (hstep : GhostStep σ σ') : σ'.WF := by
  cases hstep with
  | endBorrow hq hperm hbor => exact hσ.endBorrow hq hperm hbor

/-- Arbitrary sequences of ghost steps preserve well-formedness. -/
theorem ghostSteps_wf {σ σ' : MachineState} (hσ : σ.WF) (hsteps : GhostSteps σ σ') : σ'.WF := by
  induction hsteps with
  | refl => exact hσ
  | tail _ hstep ih => exact ghostStep_wf ih hstep

/-- If address `a` has no active borrow edges, then ghost steps cannot create any borrow edge
at `a` nor alter any pointer's permission at `a`. -/
theorem ghostSteps_preserve_addr_without_borrows {σ σ' : MachineState} (hσ : σ.WF)
    (hsteps : GhostSteps σ σ') {a : ℕ}
    (hnob : ∀ p₁ p₂, p₁.address = a → σ.borrows (p₁, p₂) = 0) :
    (∀ p₁ p₂, p₁.address = a → σ'.borrows (p₁, p₂) = 0) ∧
      (∀ p, p.address = a → σ'.perm p = σ.perm p) := by
  induction hsteps with
  | refl => exact ⟨hnob, fun _ _ ↦ rfl⟩
  | @tail σ₁ σ₂ hpre hstep ih =>
    have hσ₁ : σ₁.WF := ghostSteps_wf hσ hpre
    cases hstep with
    | @endBorrow p' p q hq hperm hbor =>
      have hspec := hσ₁.borrows_spec p' p (lt_of_lt_of_le hq hbor)
      have hne_addr : p'.address ≠ a := by
        intro heq
        have hz := ih.1 p' p heq
        rw [hz] at hbor
        exact not_lt_of_ge hbor hq
      have hne_addr_p : p.address ≠ a := by rw [← hspec.2.1]; exact hne_addr
      refine ⟨fun p₁ p₂ haddr ↦ ?_, fun r haddr ↦ ?_⟩
      · rw [MachineState.endBorrow_borrows, Finsupp.tsub_apply, Finsupp.single_apply,
          ih.1 p₁ p₂ haddr]
        simp
      · rw [MachineState.endBorrow_perm, Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_apply, Finsupp.single_apply]
        have hne1 : p' ≠ r := fun h ↦ hne_addr (h ▸ haddr)
        have hne2 : p ≠ r := fun h ↦ hne_addr_p (h ▸ haddr)
        simp only [hne1, hne2, ↓reduceIte, tsub_zero, add_zero]
        exact ih.2 r haddr

/-- Big-step pointer-aliasing-safe operational semantics of `λ_PA`. Every operation checks
its aliasing/provenance permission preconditions, and ghost borrow-ending transitions may occur
freely before and after evaluation steps. -/
inductive Eval : MachineState → Expr → MachineState → Value → Prop
  | val (σ : MachineState) (v : Value) :
      Eval σ (.pure (.val v)) σ v
  | new (σ : MachineState) (v : Value) :
      Eval σ (.new (.val v)) (σ.alloc v) (.ptr σ.freshOwningPtr)
  | free {σ : MachineState} {p : Pointer} (hown : p.isOwning)
      (hperm : σ.perm p = 1) (hmem : (σ.mem p.address).isSome) :
      Eval σ (.free (.val (.ptr p))) (σ.dealloc p) (.int 0)
  | deref {σ : MachineState} {p : Pointer} {v : Value}
      (hperm : 0 < σ.perm p) (hmem : σ.mem p.address = some v) :
      Eval σ (.deref (.val (.ptr p))) σ v
  | write {σ : MachineState} {p : Pointer} {v : Value}
      (hperm : σ.perm p = 1) (hmem : (σ.mem p.address).isSome) :
      Eval σ (.write (.val (.ptr p)) (.val v)) (σ.writeAddr p.address v) (.int 0)
  | mutBorrow {σ : MachineState} {p : Pointer}
      (hperm : σ.perm p = 1) (hmem : (σ.mem p.address).isSome) :
      Eval σ (.mutBorrow (.val (.ptr p))) (σ.doMutBorrow p) (.ptr (σ.freshMutPtr p.address))
  | shrBorrow {σ : MachineState} {p : Pointer} {q : ℚ≥0}
      (hq : 0 < q) (hperm : q ≤ σ.perm p) (hmem : (σ.mem p.address).isSome) :
      Eval σ (.shrBorrow (.val (.ptr p))) (σ.doShrBorrow p q) (.ptr (σ.freshShrPtr p.address))
  | letIn {σ σ₁ σ₂ : MachineState} {x : Var} {e₁ e₂ : Expr} {v₁ v₂ : Value} :
      Eval σ e₁ σ₁ v₁ →
      Eval σ₁ (e₂.subst x v₁) σ₂ v₂ →
      Eval σ (.letIn x e₁ e₂) σ₂ v₂
  | ghostL {σ σ₁ σ₂ : MachineState} {e : Expr} {v : Value} :
      GhostSteps σ σ₁ →
      Eval σ₁ e σ₂ v →
      Eval σ e σ₂ v
  | ghostR {σ σ₁ σ₂ : MachineState} {e : Expr} {v : Value} :
      Eval σ e σ₁ v →
      GhostSteps σ₁ σ₂ →
      Eval σ e σ₂ v

/-- Operational evaluation preserves machine-state well-formedness. -/
theorem eval_wf {σ σ' : MachineState} {e : Expr} {v : Value}
    (hσ : σ.WF) (hev : Eval σ e σ' v) : σ'.WF := by
  induction hev with
  | val => exact hσ
  | new _ w => exact hσ.alloc w
  | free hown hperm _ => exact hσ.dealloc hown hperm
  | deref => exact hσ
  | write _ hmem => exact hσ.writeAddr _ hmem
  | mutBorrow hperm _ => exact hσ.doMutBorrow hperm
  | shrBorrow hq hperm _ => exact hσ.doShrBorrow hq hperm
  | letIn _ _ ih₁ ih₂ => exact ih₂ (ih₁ hσ)
  | ghostL hgs _ ih => exact ih (ghostSteps_wf hσ hgs)
  | ghostR _ hgs ih => exact ghostSteps_wf (ih hσ) hgs

/-! ### Inversion Lemmas for `Eval` -/

/-- Inversion lemma for `letIn`. -/
theorem eval_letIn_inv {σ σ' : MachineState} {x : Var} {e₁ e₂ : Expr} {v : Value}
    (hev : Eval σ (.letIn x e₁ e₂) σ' v) :
    ∃ σ₁ v₁, Eval σ e₁ σ₁ v₁ ∧ Eval σ₁ (e₂.subst x v₁) σ' v := by
  generalize he : Expr.letIn x e₁ e₂ = e at hev
  induction hev with
  | letIn h₁ h₂ =>
    cases he
    exact ⟨_, _, h₁, h₂⟩
  | ghostL hgs _ ih =>
    obtain ⟨σ₁, v₁, h₁, h₂⟩ := ih he
    exact ⟨σ₁, v₁, Eval.ghostL hgs h₁, h₂⟩
  | ghostR _ hgs ih =>
    obtain ⟨σ₁, v₁, h₁, h₂⟩ := ih he
    exact ⟨σ₁, v₁, h₁, Eval.ghostR h₂ hgs⟩
  | _ => cases he

/-- Inversion lemma for `new`. -/
theorem eval_new_inv {σ σ' : MachineState} {v r : Value}
    (hev : Eval σ (.new (.val v)) σ' r) :
    ∃ σ₁ p, GhostSteps σ σ₁ ∧ p = σ₁.freshOwningPtr ∧ r = .ptr p ∧ p.isOwning ∧
      GhostSteps (σ₁.alloc v) σ' := by
  generalize he : Expr.new (.val v) = e at hev
  induction hev with
  | new σ₁ w =>
    cases he
    exact ⟨σ₁, σ₁.freshOwningPtr, Relation.ReflTransGen.refl, rfl, rfl,
      σ₁.freshOwningPtr_isOwning, Relation.ReflTransGen.refl⟩
  | ghostL hgs _ ih =>
    obtain ⟨σ₁, p, h1, hp, hr, hown, h2⟩ := ih he
    exact ⟨σ₁, p, Relation.ReflTransGen.trans hgs h1, hp, hr, hown, h2⟩
  | ghostR _ hgs ih =>
    obtain ⟨σ₁, p, h1, hp, hr, hown, h2⟩ := ih he
    exact ⟨σ₁, p, h1, hp, hr, hown, Relation.ReflTransGen.trans h2 hgs⟩
  | _ => cases he

/-- Inversion lemma for `free`. -/
theorem eval_free_inv {σ σ' : MachineState} {p : Pointer} {r : Value}
    (hev : Eval σ (.free (.val (.ptr p))) σ' r) :
    ∃ σ₁, GhostSteps σ σ₁ ∧ p.isOwning ∧ σ₁.perm p = 1 ∧ (σ₁.mem p.address).isSome ∧
      GhostSteps (σ₁.dealloc p) σ' ∧ r = .int 0 := by
  generalize he : Expr.free (.val (.ptr p)) = e at hev
  induction hev with
  | free hown hperm hmem =>
    cases he
    exact ⟨_, Relation.ReflTransGen.refl, hown, hperm, hmem, Relation.ReflTransGen.refl, rfl⟩
  | ghostL hgs _ ih =>
    obtain ⟨σ₁, h1, hown, hp, hm, h2, hr⟩ := ih he
    exact ⟨σ₁, Relation.ReflTransGen.trans hgs h1, hown, hp, hm, h2, hr⟩
  | ghostR _ hgs ih =>
    obtain ⟨σ₁, h1, hown, hp, hm, h2, hr⟩ := ih he
    exact ⟨σ₁, h1, hown, hp, hm, Relation.ReflTransGen.trans h2 hgs, hr⟩
  | _ => cases he

/-- Inversion lemma for `deref`. -/
theorem eval_deref_inv {σ σ' : MachineState} {p : Pointer} {r : Value}
    (hev : Eval σ (.deref (.val (.ptr p))) σ' r) :
    ∃ σ₁, GhostSteps σ σ₁ ∧ 0 < σ₁.perm p ∧ σ₁.mem p.address = some r ∧ GhostSteps σ₁ σ' := by
  generalize he : Expr.deref (.val (.ptr p)) = e at hev
  induction hev with
  | deref hperm hmem =>
    cases he
    exact ⟨_, Relation.ReflTransGen.refl, hperm, hmem, Relation.ReflTransGen.refl⟩
  | ghostL hgs _ ih =>
    obtain ⟨σ₁, h1, hp, hm, h2⟩ := ih he
    exact ⟨σ₁, Relation.ReflTransGen.trans hgs h1, hp, hm, h2⟩
  | ghostR _ hgs ih =>
    obtain ⟨σ₁, h1, hp, hm, h2⟩ := ih he
    exact ⟨σ₁, h1, hp, hm, Relation.ReflTransGen.trans h2 hgs⟩
  | _ => cases he

/-- Inversion lemma for `write`. -/
theorem eval_write_inv {σ σ' : MachineState} {p : Pointer} {v r : Value}
    (hev : Eval σ (.write (.val (.ptr p)) (.val v)) σ' r) :
    ∃ σ₁, GhostSteps σ σ₁ ∧ σ₁.perm p = 1 ∧ (σ₁.mem p.address).isSome ∧
      GhostSteps (σ₁.writeAddr p.address v) σ' ∧ r = .int 0 := by
  generalize he : Expr.write (.val (.ptr p)) (.val v) = e at hev
  induction hev with
  | write hperm hmem =>
    cases he
    exact ⟨_, Relation.ReflTransGen.refl, hperm, hmem, Relation.ReflTransGen.refl, rfl⟩
  | ghostL hgs _ ih =>
    obtain ⟨σ₁, h1, hp, hm, h2, hr⟩ := ih he
    exact ⟨σ₁, Relation.ReflTransGen.trans hgs h1, hp, hm, h2, hr⟩
  | ghostR _ hgs ih =>
    obtain ⟨σ₁, h1, hp, hm, h2, hr⟩ := ih he
    exact ⟨σ₁, h1, hp, hm, Relation.ReflTransGen.trans h2 hgs, hr⟩
  | _ => cases he

/-- Inversion lemma for `mutBorrow`. -/
theorem eval_mutBorrow_inv {σ σ' : MachineState} {p : Pointer} {r : Value}
    (hev : Eval σ (.mutBorrow (.val (.ptr p))) σ' r) :
    ∃ σ₁ p', GhostSteps σ σ₁ ∧ σ₁.perm p = 1 ∧ p' = σ₁.freshMutPtr p.address ∧ r = .ptr p' ∧
      p'.isMutRef ∧ p'.address = p.address ∧ GhostSteps (σ₁.doMutBorrow p) σ' := by
  generalize he : Expr.mutBorrow (.val (.ptr p)) = e at hev
  induction hev with
  | mutBorrow hperm _ =>
    cases he
    exact ⟨_, _, Relation.ReflTransGen.refl, hperm, rfl, rfl,
      MachineState.freshMutPtr_isMutRef _ _, MachineState.freshMutPtr_address _ _,
      Relation.ReflTransGen.refl⟩
  | ghostL hgs _ ih =>
    obtain ⟨σ₁, p', h1, hp, hp', hr, hm, ha, h2⟩ := ih he
    exact ⟨σ₁, p', Relation.ReflTransGen.trans hgs h1, hp, hp', hr, hm, ha, h2⟩
  | ghostR _ hgs ih =>
    obtain ⟨σ₁, p', h1, hp, hp', hr, hm, ha, h2⟩ := ih he
    exact ⟨σ₁, p', h1, hp, hp', hr, hm, ha, Relation.ReflTransGen.trans h2 hgs⟩
  | _ => cases he

/-- Inversion lemma for `shrBorrow`. -/
theorem eval_shrBorrow_inv {σ σ' : MachineState} {p : Pointer} {r : Value}
    (hev : Eval σ (.shrBorrow (.val (.ptr p))) σ' r) :
    ∃ σ₁ q p', GhostSteps σ σ₁ ∧ 0 < q ∧ q ≤ σ₁.perm p ∧ p' = σ₁.freshShrPtr p.address ∧
      r = .ptr p' ∧ p'.isSharedRef ∧ p'.address = p.address ∧
      GhostSteps (σ₁.doShrBorrow p q) σ' := by
  generalize he : Expr.shrBorrow (.val (.ptr p)) = e at hev
  induction hev with
  | shrBorrow hq hperm _ =>
    cases he
    exact ⟨_, _, _, Relation.ReflTransGen.refl, hq, hperm, rfl, rfl,
      MachineState.freshShrPtr_isSharedRef _ _, MachineState.freshShrPtr_address _ _,
      Relation.ReflTransGen.refl⟩
  | ghostL hgs _ ih =>
    obtain ⟨σ₁, q, p', h1, hq, hp, hp', hr, hs, ha, h2⟩ := ih he
    exact ⟨σ₁, q, p', Relation.ReflTransGen.trans hgs h1, hq, hp, hp', hr, hs, ha, h2⟩
  | ghostR _ hgs ih =>
    obtain ⟨σ₁, q, p', h1, hq, hp, hp', hr, hs, ha, h2⟩ := ih he
    exact ⟨σ₁, q, p', h1, hq, hp, hp', hr, hs, ha, Relation.ReflTransGen.trans h2 hgs⟩
  | _ => cases he

/-! ### Soundness of View Shifts and the `λ_PA` Hoare Logic -/

/-- Soundness of view shifts (`P ⇛ Q`): any derivable view shift preserves well-formedness,
realizes a sequence of borrow-ending ghost transitions, and leaves any framed heap `h_f` intact. -/
theorem viewShift_sound {P Q : Assertion} (hvs : P ⇛ Q) :
    ∀ (σ : MachineState) (h_p h_f : FractionalHeap),
      σ.WF → h_p ∈ P → σ.toFractionalHeap = h_p + h_f →
      ∃ σ' h_q, σ'.WF ∧ GhostSteps σ σ' ∧ h_q ∈ Q ∧ σ'.toFractionalHeap = h_q + h_f := by
  induction hvs with
  | subset hsub =>
    intro σ h_p h_f hσ hp hsplit
    exact ⟨σ, h_p, hσ, Relation.ReflTransGen.refl, hsub hp, hsplit⟩
  | trans _ _ ih₁ ih₂ =>
    intro σ h_p h_f hσ hp hsplit
    obtain ⟨σ₁, h_r, hσ₁, hgs₁, hr, hsplit₁⟩ := ih₁ σ h_p h_f hσ hp hsplit
    obtain ⟨σ₂, h_q, hσ₂, hgs₂, hq, hsplit₂⟩ := ih₂ σ₁ h_r h_f hσ₁ hr hsplit₁
    exact ⟨σ₂, h_q, hσ₂, Relation.ReflTransGen.trans hgs₁ hgs₂, hq, hsplit₂⟩
  | frame _ ih =>
    intro σ h_rp h_f hσ hrp hsplit
    rw [mem_sepConj_iff] at hrp
    obtain ⟨_, h_r, h_p, rfl, hr, hp⟩ := hrp
    have hsplit' : σ.toFractionalHeap = h_p + (h_r + h_f) := by
      rw [hsplit, add_assoc, add_left_comm h_r h_p h_f]
    obtain ⟨σ', h_q, hσ', hgs, hq, hsplit''⟩ := ih σ h_p (h_r + h_f) hσ hp hsplit'
    have hvalid : (h_q + h_r).Valid := fun c ↦ by
      have hle := hσ'.toFractionalHeap_valid c
      rw [hsplit'', Finsupp.add_apply, Finsupp.add_apply, ← add_assoc] at hle
      exact le_trans le_self_add hle
    refine ⟨σ', h_q + h_r, hσ', hgs, ?_, ?_⟩
    · rw [mem_sepConj_iff]
      exact ⟨hvalid, h_q, h_r, rfl, hq, hr⟩
    · rw [hsplit'', add_assoc]
  | @refEnd p' p q v hq hq1 =>
    intro σ h_p h_f hσ hp hsplit
    rw [mem_sepConj_iff] at hp
    obtain ⟨_, h₁, h₂, rfl, hpt, hre⟩ := hp
    rw [mem_pointsTo_iff] at hpt
    rw [mem_refEnd_iff] at hre
    obtain ⟨_, _, rfl⟩ := hpt
    obtain ⟨_, _, rfl⟩ := hre
    have hsp_pt := congrArg (fun f : FractionalHeap ↦ f (.pointsTo p' v)) hsplit
    rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.single_eq_same, Finsupp.single_apply] at hsp_pt
    have h0_pt : Chunk.refEnd p' p ≠ Chunk.pointsTo p' v := by simp
    simp only [h0_pt, ↓reduceIte, add_zero] at hsp_pt
    have hmem' : σ.mem p'.address = some v := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hsp_pt
      qify at hsp_pt hq
      linarith [NNRat.coe_nonneg (h_f (.pointsTo p' v))]
    have hperm : q ≤ σ.perm p' := by
      simp only [hmem', ↓reduceIte] at hsp_pt
      qify at hsp_pt ⊢
      linarith [NNRat.coe_nonneg (h_f (.pointsTo p' v))]
    have hsp_re := congrArg (fun f : FractionalHeap ↦ f (.refEnd p' p)) hsplit
    rw [MachineState.toFractionalHeap_refEnd, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_eq_same] at hsp_re
    have h0_re : Chunk.pointsTo p' v ≠ Chunk.refEnd p' p := by simp
    simp only [h0_re, ↓reduceIte, zero_add] at hsp_re
    have hbor : q ≤ σ.borrows (p', p) := by
      qify at hsp_re ⊢
      linarith [NNRat.coe_nonneg (h_f (.refEnd p' p))]
    refine ⟨σ.endBorrow p' p q, Finsupp.single (.pointsTo p v) q,
      hσ.endBorrow hq hperm hbor,
      Relation.ReflTransGen.single (GhostStep.endBorrow hq hperm hbor),
      single_mem_pointsTo hq hq1,
      hσ.endBorrow_toFractionalHeap hq hsplit⟩

/-- Soundness of the `λ_PA` Hoare logic with respect to the borrow-flow operational semantics:
every derivable triple `{ P } e { Q }` evaluates safely from any well-formed machine state
splitting as `h_p + h_f` (`h_p ∈ P`), preserving `WF`, preserving the frame `h_f`, and
satisfying `Q v` on termination. -/
theorem hoare_sound {P : Assertion} {e : Expr} {Q : Value → Assertion} (hder : Hoare P e Q) :
    ∀ (σ : MachineState) (h_p h_f : FractionalHeap),
      σ.WF → h_p ∈ P → σ.toFractionalHeap = h_p + h_f →
      ∃ σ' v h_q, σ'.WF ∧ Eval σ e σ' v ∧ h_q ∈ Q v ∧ σ'.toFractionalHeap = h_q + h_f := by
  induction hder with
  | val v =>
    intro σ h_p h_f hσ hp hsplit
    rw [mem_emp_iff] at hp
    subst hp
    refine ⟨σ, v, 0, hσ, Eval.val σ v, ?_, hsplit⟩
    rw [mem_pure_iff]
    exact ⟨rfl, rfl⟩
  | new v =>
    intro σ h_p h_f hσ hp hsplit
    rw [mem_emp_iff] at hp
    subst hp
    rw [zero_add] at hsplit
    refine ⟨σ.alloc v, .ptr σ.freshOwningPtr, Finsupp.single (.pointsTo σ.freshOwningPtr v) 1,
      hσ.alloc v, Eval.new σ v, ?_, ?_⟩
    · rw [mem_ex_iff]
      refine ⟨σ.freshOwningPtr, ?_⟩
      rw [mem_pure_sepConj_iff]
      exact ⟨⟨rfl, σ.freshOwningPtr_isOwning⟩, single_mem_pointsTo zero_lt_one le_rfl⟩
    · rw [hσ.alloc_toFractionalHeap v, hsplit]
  | @free p v hown =>
    intro σ h_p h_f hσ hp hsplit
    rw [mem_pointsTo_iff] at hp
    obtain ⟨_, _, rfl⟩ := hp
    have hsp := congrArg (fun f : FractionalHeap ↦ f (.pointsTo p v)) hsplit
    rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.single_eq_same] at hsp
    have hmem : σ.mem p.address = some v := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hsp
      qify at hsp
      linarith [NNRat.coe_nonneg (h_f (.pointsTo p v))]
    simp only [hmem, ↓reduceIte] at hsp
    have h1 : σ.perm p = 1 :=
      le_antisymm (hσ.perm_le_one p)
        (by qify at hsp ⊢; linarith [NNRat.coe_nonneg (h_f (.pointsTo p v))])
    refine ⟨σ.dealloc p, .int 0, 0, hσ.dealloc hown h1,
      Eval.free hown h1 (by simp [hmem]), zero_mem_emp, ?_⟩
    rw [zero_add]
    exact hσ.dealloc_toFractionalHeap h1 hmem hsplit
  | @read p q v hq hq1 =>
    intro σ h_p h_f hσ hp hsplit
    rw [mem_pointsTo_iff] at hp
    obtain ⟨_, _, rfl⟩ := hp
    have hsp := congrArg (fun f : FractionalHeap ↦ f (.pointsTo p v)) hsplit
    rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.single_eq_same] at hsp
    have hmem : σ.mem p.address = some v := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hsp
      qify at hsp hq
      linarith [NNRat.coe_nonneg (h_f (.pointsTo p v))]
    simp only [hmem, ↓reduceIte] at hsp
    have hpos : 0 < σ.perm p := by
      qify at hsp hq ⊢
      linarith [NNRat.coe_nonneg (h_f (.pointsTo p v))]
    refine ⟨σ, v, Finsupp.single (.pointsTo p v) q, hσ, Eval.deref hpos hmem, ?_, hsplit⟩
    rw [mem_sepConj_pure_iff]
    exact ⟨single_mem_pointsTo hq hq1, rfl⟩
  | @write p v₀ v =>
    intro σ h_p h_f hσ hp hsplit
    rw [mem_pointsTo_iff] at hp
    obtain ⟨_, _, rfl⟩ := hp
    have hsp := congrArg (fun f : FractionalHeap ↦ f (.pointsTo p v₀)) hsplit
    rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.single_eq_same] at hsp
    have hmem : σ.mem p.address = some v₀ := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hsp
      qify at hsp
      linarith [NNRat.coe_nonneg (h_f (.pointsTo p v₀))]
    simp only [hmem, ↓reduceIte] at hsp
    have h1 : σ.perm p = 1 :=
      le_antisymm (hσ.perm_le_one p)
        (by qify at hsp ⊢; linarith [NNRat.coe_nonneg (h_f (.pointsTo p v₀))])
    refine ⟨σ.writeAddr p.address v, .int 0, Finsupp.single (.pointsTo p v) 1,
      hσ.writeAddr v (by simp [hmem]), Eval.write h1 (by simp [hmem]),
      single_mem_pointsTo zero_lt_one le_rfl,
      hσ.writeAddr_toFractionalHeap h1 hmem hsplit⟩
  | @mutBorrow p v =>
    intro σ h_p h_f hσ hp hsplit
    rw [mem_pointsTo_iff] at hp
    obtain ⟨_, _, rfl⟩ := hp
    have hsp := congrArg (fun f : FractionalHeap ↦ f (.pointsTo p v)) hsplit
    rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.single_eq_same] at hsp
    have hmem : σ.mem p.address = some v := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hsp
      qify at hsp
      linarith [NNRat.coe_nonneg (h_f (.pointsTo p v))]
    simp only [hmem, ↓reduceIte] at hsp
    have h1 : σ.perm p = 1 :=
      le_antisymm (hσ.perm_le_one p)
        (by qify at hsp ⊢; linarith [NNRat.coe_nonneg (h_f (.pointsTo p v))])
    let p' := σ.freshMutPtr p.address
    have hσ' : (σ.doMutBorrow p).WF := hσ.doMutBorrow h1
    have hheap' :
        (σ.doMutBorrow p).toFractionalHeap =
          (Finsupp.single (.pointsTo p' v) 1 + Finsupp.single (.refEnd p' p) 1) + h_f :=
      hσ.doMutBorrow_toFractionalHeap h1 hmem hsplit
    have hvalid :
        FractionalHeap.Valid
          (Finsupp.single (Chunk.pointsTo p' v) 1 + Finsupp.single (Chunk.refEnd p' p) 1) :=
      fun c ↦ by
        have hle := hσ'.toFractionalHeap_valid c
        rw [hheap', Finsupp.add_apply] at hle
        exact le_trans le_self_add hle
    refine ⟨σ.doMutBorrow p, .ptr p',
      Finsupp.single (.pointsTo p' v) 1 + Finsupp.single (.refEnd p' p) 1,
      hσ', Eval.mutBorrow h1 (by simp [hmem]), ?_, hheap'⟩
    rw [mem_ex_iff]
    refine ⟨p', ?_⟩
    rw [mem_pure_sepConj_iff]
    refine ⟨rfl, ?_⟩
    rw [mem_sepConj_iff]
    exact ⟨hvalid, _, _, rfl, single_mem_pointsTo zero_lt_one le_rfl,
      single_mem_refEnd zero_lt_one le_rfl⟩
  | @shrBorrow p q v hq hq1 =>
    intro σ h_p h_f hσ hp hsplit
    rw [mem_pointsTo_iff] at hp
    obtain ⟨_, _, rfl⟩ := hp
    have hsp := congrArg (fun f : FractionalHeap ↦ f (.pointsTo p v)) hsplit
    rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.single_eq_same] at hsp
    have hmem : σ.mem p.address = some v := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hsp
      qify at hsp hq
      linarith [NNRat.coe_nonneg (h_f (.pointsTo p v))]
    simp only [hmem, ↓reduceIte] at hsp
    have hle : q ≤ σ.perm p := by
      qify at hsp ⊢
      linarith [NNRat.coe_nonneg (h_f (.pointsTo p v))]
    have hq₂ : 0 < q / (2 : ℚ≥0) := div_pos hq (by norm_num)
    have hq₂1 : q / (2 : ℚ≥0) ≤ 1 := by
      qify at hq1 ⊢
      linarith
    let p' := σ.freshShrPtr p.address
    have hσ' : (σ.doShrBorrow p q).WF := hσ.doShrBorrow hq hle
    have hheap' :
        (σ.doShrBorrow p q).toFractionalHeap =
          (Finsupp.single (.pointsTo p v) (q / (2 : ℚ≥0)) +
            (Finsupp.single (.pointsTo p' v) (q / (2 : ℚ≥0)) +
              Finsupp.single (.refEnd p' p) (q / (2 : ℚ≥0)))) + h_f := by
      rw [hσ.doShrBorrow_toFractionalHeap hq hmem hsplit]
      simp only [p', add_assoc]
    have hvalid₁ :
        FractionalHeap.Valid
          (Finsupp.single (Chunk.pointsTo p v) (q / (2 : ℚ≥0)) +
            (Finsupp.single (Chunk.pointsTo p' v) (q / (2 : ℚ≥0)) +
              Finsupp.single (Chunk.refEnd p' p) (q / (2 : ℚ≥0)))) := fun c ↦ by
      have hle' := hσ'.toFractionalHeap_valid c
      rw [hheap', Finsupp.add_apply] at hle'
      exact le_trans le_self_add hle'
    have hvalid₂ :
        FractionalHeap.Valid
          (Finsupp.single (Chunk.pointsTo p' v) (q / (2 : ℚ≥0)) +
            Finsupp.single (Chunk.refEnd p' p) (q / (2 : ℚ≥0))) := fun c ↦ by
      have hle' := hvalid₁ c
      rw [Finsupp.add_apply] at hle'
      exact le_trans le_add_self hle'
    refine ⟨σ.doShrBorrow p q, .ptr p',
      Finsupp.single (.pointsTo p v) (q / (2 : ℚ≥0)) +
        (Finsupp.single (.pointsTo p' v) (q / (2 : ℚ≥0)) +
          Finsupp.single (.refEnd p' p) (q / (2 : ℚ≥0))),
      hσ', Eval.shrBorrow hq hle (by simp [hmem]), ?_, hheap'⟩
    · rw [mem_ex_iff]
      refine ⟨p', ?_⟩
      rw [mem_pure_sepConj_iff]
      refine ⟨rfl, ?_⟩
      rw [mem_sepConj_iff]
      refine ⟨hvalid₁, _, _, rfl, single_mem_pointsTo hq₂ hq₂1, ?_⟩
      rw [mem_sepConj_iff]
      exact ⟨hvalid₂, _, _, rfl, single_mem_pointsTo hq₂ hq₂1, single_mem_refEnd hq₂ hq₂1⟩
  | letIn _ _ ih₁ ih₂ =>
    intro σ h_p h_f hσ hp hsplit
    obtain ⟨σ₁, v₁, h_r, hσ₁, hev₁, hr, hsplit₁⟩ := ih₁ σ h_p h_f hσ hp hsplit
    obtain ⟨σ₂, v₂, h_q, hσ₂, hev₂, hq, hsplit₂⟩ := ih₂ v₁ σ₁ h_r h_f hσ₁ hr hsplit₁
    exact ⟨σ₂, v₂, h_q, hσ₂, Eval.letIn hev₁ hev₂, hq, hsplit₂⟩
  | frame _ ih =>
    intro σ h_rp h_f hσ hrp hsplit
    rw [mem_sepConj_iff] at hrp
    obtain ⟨_, h_r, h_p, rfl, hr, hp⟩ := hrp
    have hsplit' : σ.toFractionalHeap = h_p + (h_r + h_f) := by
      rw [hsplit, add_assoc, add_left_comm h_r h_p h_f]
    obtain ⟨σ', v, h_q, hσ', hev, hq, hsplit''⟩ := ih σ h_p (h_r + h_f) hσ hp hsplit'
    have hvalid : (h_q + h_r).Valid := fun c ↦ by
      have hle := hσ'.toFractionalHeap_valid c
      rw [hsplit'', Finsupp.add_apply, Finsupp.add_apply, ← add_assoc] at hle
      exact le_trans le_self_add hle
    refine ⟨σ', v, h_q + h_r, hσ', hev, ?_, ?_⟩
    · rw [mem_sepConj_iff]
      exact ⟨hvalid, h_q, h_r, rfl, hq, hr⟩
    · rw [hsplit'', add_assoc]
  | conseq hpre _ hpost ih =>
    intro σ h_p h_f hσ hp hsplit
    obtain ⟨σ₁, h_p', hσ₁, hgs₁, hp', hsplit₁⟩ := viewShift_sound hpre σ h_p h_f hσ hp hsplit
    obtain ⟨σ₂, v, h_q, hσ₂, hev, hq, hsplit₂⟩ := ih σ₁ h_p' h_f hσ₁ hp' hsplit₁
    obtain ⟨σ₃, h_q', hσ₃, hgs₂, hq', hsplit₃⟩ :=
      viewShift_sound (hpost v) σ₂ h_q h_f hσ₂ hq hsplit₂
    exact ⟨σ₃, v, h_q', hσ₃, Eval.ghostR (Eval.ghostL hgs₁ hev) hgs₂, hq', hsplit₃⟩
  | ex _ ih =>
    intro σ h_p h_f hσ hp hsplit
    rw [mem_ex_iff] at hp
    obtain ⟨x, hpx⟩ := hp
    exact ih x σ h_p h_f hσ hpx hsplit

/-- Closed-program safety corollary: any `λ_PA` program verified from `emp` evaluates safely
from `MachineState.empty` without pointer-aliasing undefined behavior. -/
theorem hoare_empty_safe {e : Expr} {Q : Value → Assertion} (hder : Hoare emp e Q) :
    ∃ σ' v, σ'.WF ∧ Eval MachineState.empty e σ' v ∧ σ'.toFractionalHeap ∈ Q v := by
  obtain ⟨σ', v, h_q, hσ', hev, hq, hsplit⟩ :=
    hoare_sound hder MachineState.empty 0 0 MachineState.empty_wf zero_mem_emp (by simp)
  rw [add_zero] at hsplit
  exact ⟨σ', v, hσ', hev, hsplit ▸ hq⟩

end Papers.arxiv_2603_28326

end
