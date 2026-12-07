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

public import Papers.arxiv_2509_05586.QueueIdeals

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Queue Saturation Algorithm and Theorem 6.4 (Section 6.2 Part 2)

Formalization of Algorithm 3 (`queueLin`, `algo/queue-algo.tex`), Corollary 6.3, and Theorem 6.4
(`queue-language-reachability.tex:212-246`) of *Fixed Parameter Tractable Linearizability
Monitoring* (`arXiv:2509.05586`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Algorithm 3 (`queueLin`) and Saturation Table `M(I₁, I₂)`**:
   `queueControls`, `QueueStep`, `queueSaturateStep`, `queueSaturatedTriples`, `queueIdealTable`,
   `queueLin`, and `mem_queueIdealTable_iff`.
2. **Table Multiplicity & Worklist Size Bounds**:
   `card_queueIdealTable_le_one` (proving `|M(I₁, I₂)| ≤ 1` via FIFO multiset conservation),
   `card_queueIdealTable_le_procs` (`|M(I₁, I₂)| ≤ k + 1`), and `card_queueSaturatedTriples_le`
   (`|queueSaturatedTriples H| ≤ |N_H|^2 ≤ (k + 1) * |N_H|^2`).
3. **Corollary 6.3, Theorem 6.4, and Non-Vacuity Witness**:
   `cor_6_3_queue_lin_correct`, `thm_6_4_queue_fpt` (`O(k · 2^{2k} · n^2)`), and 2-process
   concurrent queue witness `nonvacuous_queue_fpt_witness`.
-/

public section

namespace Papers.arxiv_2509_05586

open PaperLib
open PaperLib.IntervalOrder
open PaperLib.FormalLanguage

section SaturationAlgorithmAndTheorem64

variable {Id P V : Type*}

/-- Triple `(I₁, I₂, c)` in the worklist saturation domain of Algorithm 3. -/
abbrev QueueTriple (Id P V : Type*) :=
  Finset (Operation Id P QueueMethod (Option V) (QueueRet V)) ×
    Finset (Operation Id P QueueMethod (Option V) (QueueRet V)) × Option V

/-- Finite control domain `Vals_H ⊎ {⊥}` for Algorithm 3 (`queue-language-reachability.tex:214`). -/
def queueControls [DecidableEq V]
    (H : History Id P QueueMethod (Option V) (QueueRet V)) : Finset (Option V) :=
  insert none ((queueHistoryValues H).image some)

/-- Finite universe `N_H × N_H × (Vals_H ⊎ {⊥})` of triples `(I₁, I₂, c)` for Algorithm 3. -/
noncomputable def queueTripleUniv [DecidableEq V]
    (H : History Id P QueueMethod (Option V) (QueueRet V)) :
    Finset (QueueTriple Id P V) :=
  (frontierGraph H).nodes ×ˢ ((frontierGraph H).nodes ×ˢ queueControls H)

/-- One-step transition `(I₁, I₂, c) →_queue (J₁, J₂, c')` induced by the clauses of
Definition 6.1 (`queue-language-reachability.tex:216-218`, `algo/queue-algo.tex:15`). -/
def QueueStep [DecidableEq V]
    (H : History Id P QueueMethod (Option V) (QueueRet V))
    (t₁ t₂ : QueueTriple Id P V) : Prop :=
  let I₁ := t₁.1
  let I₂ := t₁.2.1
  let c := t₁.2.2
  let J₁ := t₂.1
  let J₂ := t₂.2.1
  let c' := t₂.2.2
  let E := (frontierGraph H).edges
  (I₁ = I₂ ∧ c = none ∧ J₁ = I₁ ∧ c' = none ∧ (I₁, mkDeqFail, J₂) ∈ E) ∨
  (I₁ = I₂ ∧ c = none ∧ J₁ = I₁ ∧ c' = none ∧ (I₁, mkQPeekFail, J₂) ∈ E) ∨
  (∃ v, c = some v ∧ J₁ = I₁ ∧ I₁ ⊆ I₂ ∧ I₂ ⊆ J₂ ∧ c' = some v ∧ (I₂, mkQPeek v, J₂) ∈ E) ∨
  (∃ v, c = some v ∧ J₁ = I₁ ∧ I₁ ⊆ I₂ ∧ I₂ ⊆ J₂ ∧ c' = none ∧ (I₂, mkDeq v, J₂) ∈ E) ∨
  (J₁ = I₁ ∧ c' = c ∧ I₁ ⊆ I₂ ∧ I₂ ⊆ J₂ ∧
    ∃ v ∈ queueHistoryValues H, (I₂, mkEnq v, J₂) ∈ E) ∨
  (∃ v, c' = some v ∧ c = none ∧ J₂ = I₂ ∧ I₁ ⊆ J₁ ∧ J₁ ⊆ I₂ ∧ (I₁, mkEnq v, J₁) ∈ E) ∨
  (J₂ = I₂ ∧ c' = c ∧ I₁ ⊆ J₁ ∧ J₁ ⊆ I₂ ∧
    ((I₁, mkQPeekFail, J₁) ∈ E ∨ (I₁, mkDeqFail, J₁) ∈ E ∨
      ∃ u ∈ queueHistoryValues H, (I₁, mkQPeek u, J₁) ∈ E ∨ (I₁, mkDeq u, J₁) ∈ E))

private theorem edge_val_mem_queueHistoryValues [DecidableEq V]
    {H : History Id P QueueMethod (Option V) (QueueRet V)}
    {U W : Finset (Operation Id P QueueMethod (Option V) (QueueRet V))}
    {op : QueueAlpha V} {v : V}
    (he : (U, op, W) ∈ (frontierGraph H).edges)
    (hv : op = mkEnq v ∨ op = mkQPeek v ∨ op = mkDeq v) :
    v ∈ queueHistoryValues H := by
  obtain ⟨o, heo, habs⟩ := mem_frontierGraph_edges.mp he
  obtain ⟨_, hW_id, _, hmem⟩ := mem_idealEdges.mp heo
  have hoH : o ∈ H := (isFinsetIdeal_iff.mp hW_id).1 ((hmem o).mpr (Or.inl rfl))
  rw [mem_queueHistoryValues_iff]
  refine ⟨o, hoH, ?_⟩
  rcases hv with rfl | rfl | rfl
  · exact Or.inl (congrArg AbstractOp.arg habs)
  · exact Or.inr (congrArg AbstractOp.ret habs)
  · exact Or.inr (congrArg AbstractOp.ret habs)

/-- Monotone worklist-expansion step `S ↦ {t₂ ∈ U | t₂ ∈ S ∨ ∃ t₁ ∈ S, QueueStep H t₁ t₂}` of
Algorithm 3 (`algo/queue-algo.tex:13-19`). -/
noncomputable def queueSaturateStep [DecidableEq V]
    (H : History Id P QueueMethod (Option V) (QueueRet V))
    (S : Finset (QueueTriple Id P V)) : Finset (QueueTriple Id P V) :=
  (queueTripleUniv H).filter fun t₂ ↦
    @decide (t₂ ∈ S ∨ ∃ t₁ ∈ S, QueueStep H t₁ t₂) (Classical.propDecidable _)

/-- Saturated set of triples `(I₁, I₂, c)` computed by Algorithm 3 (`algo/queue-algo.tex:8-19`). -/
noncomputable def queueSaturatedTriples [DecidableEq V]
    (H : History Id P QueueMethod (Option V) (QueueRet V)) :
    Finset (QueueTriple Id P V) :=
  Nat.iterate (queueSaturateStep H) (queueTripleUniv H).card {(∅, ∅, none)}

/-- Saturation table `M(I₁, I₂) = {c | (I₁, I₂, c) ∈ queueSaturatedTriples H}` of Algorithm 3
(`queue-language-reachability.tex:214-215`, `algo/queue-algo.tex:8-20`). -/
noncomputable def queueIdealTable [DecidableEq V]
    (H : History Id P QueueMethod (Option V) (QueueRet V))
    (I₁ I₂ : Finset (Operation Id P QueueMethod (Option V) (QueueRet V))) :
    Finset (Option V) :=
  (queueControls H).filter fun c ↦
    @decide ((I₁, I₂, c) ∈ queueSaturatedTriples H) (Classical.propDecidable _)

/-- **Algorithm 3 (`QueueLin`)** (`algo/queue-algo.tex:6-22`): returns `true` iff there exists
`I' ∈ (frontierGraph H).nodes` such that `M(I', H) ≠ ∅`. -/
noncomputable def queueLin [DecidableEq V]
    (H : History Id P QueueMethod (Option V) (QueueRet V)) : Bool :=
  @decide (∃ I' ∈ (frontierGraph H).nodes, (queueIdealTable H I' H).Nonempty)
    (Classical.propDecidable _)

private theorem queueSaturatedTriples_subset_univ [DecidableEq V]
    (H : History Id P QueueMethod (Option V) (QueueRet V)) :
    queueSaturatedTriples H ⊆ queueTripleUniv H := by
  have hiter : ∀ k, Nat.iterate (queueSaturateStep H) k {(∅, ∅, none)} ⊆ queueTripleUniv H := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simp only [Function.iterate_zero_apply, Finset.mem_singleton] at ht
      subst ht
      have h0 : ∅ ∈ (frontierGraph H).nodes :=
        mem_frontierGraph_nodes.mpr (isFinsetIdeal_empty happensBefore H)
      have hc0 : (none : Option V) ∈ queueControls H := Finset.mem_insert_self _ _
      exact Finset.mem_product.mpr ⟨h0, Finset.mem_product.mpr ⟨h0, hc0⟩⟩
    | succ j _ =>
      rw [Function.iterate_succ_apply']
      exact Finset.filter_subset _ _
  exact hiter _

/-- Exactness of the Algorithm 3 saturation table: `c ∈ queueIdealTable H I₁ I₂` iff
`QueueIdealRel H c I₁ I₂`. -/
theorem mem_queueIdealTable_iff [DecidableEq V]
    (H : History Id P QueueMethod (Option V) (QueueRet V))
    (I₁ I₂ : Finset (Operation Id P QueueMethod (Option V) (QueueRet V))) (c : Option V) :
    c ∈ queueIdealTable H I₁ I₂ ↔ QueueIdealRel H c I₁ I₂ := by
  classical
  let U := queueTripleUniv H
  let F := queueSaturateStep H
  let S₀ : Finset (QueueTriple Id P V) := {(∅, ∅, none)}
  have h0_in_U : S₀ ⊆ U := by
    intro t ht
    simp only [S₀, Finset.mem_singleton] at ht
    subst ht
    have h0 : ∅ ∈ (frontierGraph H).nodes :=
      mem_frontierGraph_nodes.mpr (isFinsetIdeal_empty happensBefore H)
    have hc0 : (none : Option V) ∈ queueControls H := Finset.mem_insert_self _ _
    exact Finset.mem_product.mpr ⟨h0, Finset.mem_product.mpr ⟨h0, hc0⟩⟩
  have hsub_F : ∀ S ⊆ U, S ⊆ F S ∧ F S ⊆ U := by
    intro S hSU
    refine ⟨fun t ht ↦ ?_, Finset.filter_subset _ U⟩
    dsimp only [F, queueSaturateStep]
    rw [Finset.mem_filter]
    exact ⟨hSU ht, (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr (Or.inl ht)⟩
  have hiter_sub : ∀ k, Nat.iterate F k S₀ ⊆ U := by
    intro k
    induction k with
    | zero => exact h0_in_U
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (hsub_F _ ih).2
  have hstep_sound : ∀ {t₁ t₂},
      QueueIdealRel H t₁.2.2 t₁.1 t₁.2.1 → QueueStep H t₁ t₂ →
      QueueIdealRel H t₂.2.2 t₂.1 t₂.2.1 := by
    rintro ⟨A₁, A₂, d₁⟩ ⟨B₁, B₂, d₂⟩ hrel hstep
    dsimp only [QueueStep] at hrel hstep ⊢
    rcases hstep with
      ⟨rfl, rfl, rfl, rfl, he⟩ |
      ⟨rfl, rfl, rfl, rfl, he⟩ |
      ⟨v, rfl, rfl, h12, h23, rfl, he⟩ |
      ⟨v, rfl, rfl, h12, h23, rfl, he⟩ |
      ⟨rfl, rfl, h12, h23, v, _, he⟩ |
      ⟨v, rfl, rfl, rfl, h12, h23, he⟩ |
      ⟨rfl, rfl, h12, h23, hcases⟩
    · exact .deq_fail hrel he
    · exact .peek_fail hrel he
    · exact .peek_front hrel h12 h23 he
    · exact .deq_front hrel h12 h23 he
    · exact .enq_defer hrel h12 h23 he
    · exact .enq_reg hrel h12 h23 he
    · rcases hcases with he | he | ⟨u, _, he | he⟩
      · exact .peek_skip_fail hrel h12 h23 he
      · exact .deq_skip_fail hrel h12 h23 he
      · exact .peek_skip_val hrel h12 h23 he
      · exact .deq_skip_val hrel h12 h23 he
  have hiter_sound : ∀ k t, t ∈ Nat.iterate F k S₀ → QueueIdealRel H t.2.2 t.1 t.2.1 := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simp only [Function.iterate_zero_apply, S₀, Finset.mem_singleton] at ht
      subst ht
      exact .base
    | succ j ih =>
      intro t ht
      rw [Function.iterate_succ_apply'] at ht
      dsimp only [F, queueSaturateStep] at ht
      rw [Finset.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _)] at ht
      rcases ht.2 with hprev | ⟨t₁, ht₁, hstep⟩
      · exact ih t hprev
      · exact hstep_sound (ih t₁ ht₁) hstep
  have hfix : F (Nat.iterate F U.card S₀) = Nat.iterate F U.card S₀ := by
    by_contra hne
    have hstrict_all : ∀ j ≤ U.card, j + 1 ≤ (Nat.iterate F j S₀).card := by
      intro j
      induction j with
      | zero => intro _; simp [S₀]
      | succ m ih =>
        intro hm_le
        have hprev := ih (Nat.le_of_succ_le hm_le)
        rw [Function.iterate_succ_apply']
        have hnot_fix : F (Nat.iterate F m S₀) ≠ Nat.iterate F m S₀ := by
          intro hfix_m
          have hconst : ∀ r, Nat.iterate F (m + r) S₀ = Nat.iterate F m S₀ := by
            intro r
            induction r with
            | zero => rfl
            | succ r ih_r =>
              rw [← Nat.add_assoc, Function.iterate_succ_apply', ih_r, hfix_m]
          have heq_U := hconst (U.card - m)
          rw [Nat.add_sub_of_le (Nat.le_of_succ_le hm_le)] at heq_U
          rw [heq_U, hfix_m] at hne
          exact hne rfl
        have hsub_m := (hsub_F _ (hiter_sub m)).1
        have hssub : Nat.iterate F m S₀ ⊂ F (Nat.iterate F m S₀) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub_m, hnot_fix.symm⟩
        have hlt_card := Finset.card_lt_card hssub
        omega
    have h1 := hstrict_all U.card le_rfl
    have h2 := Finset.card_le_card (hiter_sub U.card)
    omega
  let S_inf := Nat.iterate F U.card S₀
  have h0_mem_inf : (∅, ∅, none) ∈ S_inf := by
    have hmono : ∀ k, S₀ ⊆ Nat.iterate F k S₀ := by
      intro k
      induction k with
      | zero => exact Finset.Subset.refl _
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (hsub_F _ (hiter_sub j)).1
    exact hmono U.card (Finset.mem_singleton_self _)
  have hrel_in_U : ∀ {d A₁ A₂}, QueueIdealRel H d A₁ A₂ → (A₁, A₂, d) ∈ U := by
    intro d A₁ A₂ hr
    obtain ⟨hA₁, hA₂, _⟩ := hr.nodes_and_subset
    have hd : d ∈ queueControls H := by
      cases d with
      | none => exact Finset.mem_insert_self _ _
      | some v =>
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, hr.val_mem v rfl, rfl⟩)
    exact Finset.mem_product.mpr ⟨hA₁, Finset.mem_product.mpr ⟨hA₂, hd⟩⟩
  have hclosed_step : ∀ {t₁ t₂},
      t₁ ∈ S_inf → t₂ ∈ U → QueueStep H t₁ t₂ → t₂ ∈ S_inf := by
    intro t₁ t₂ ht₁ ht₂U hst
    have hmemF : t₂ ∈ F S_inf := by
      dsimp only [F, queueSaturateStep]
      rw [Finset.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _)]
      exact ⟨ht₂U, Or.inr ⟨t₁, ht₁, hst⟩⟩
    rwa [hfix] at hmemF
  dsimp only [queueIdealTable]
  rw [Finset.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _)]
  constructor
  · rintro ⟨_, hmem⟩
    exact hiter_sound U.card (I₁, I₂, c) hmem
  · intro hr
    have hc_ctrl : c ∈ queueControls H :=
      (Finset.mem_product.mp (Finset.mem_product.mp (hrel_in_U hr)).2).2
    have hall : ∀ {d A₁ A₂}, QueueIdealRel H d A₁ A₂ → (A₁, A₂, d) ∈ S_inf := by
      intro d A₁ A₂ h
      induction h with
      | base => exact h0_mem_inf
      | deq_fail hprev he ih =>
        exact hclosed_step ih (hrel_in_U (.deq_fail hprev he))
          (Or.inl ⟨rfl, rfl, rfl, rfl, he⟩)
      | peek_fail hprev he ih =>
        exact hclosed_step ih (hrel_in_U (.peek_fail hprev he))
          (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, he⟩))
      | peek_front hprev h12 h23 he ih =>
        exact hclosed_step ih (hrel_in_U (.peek_front hprev h12 h23 he))
          (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, h12, h23, rfl, he⟩)))
      | deq_front hprev h12 h23 he ih =>
        exact hclosed_step ih (hrel_in_U (.deq_front hprev h12 h23 he))
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, h12, h23, rfl, he⟩))))
      | @enq_defer v_bot v A₁ A₂ A₃ hprev h12 h23 he ih =>
        have hv := edge_val_mem_queueHistoryValues he (Or.inl rfl)
        exact hclosed_step ih (hrel_in_U (.enq_defer hprev h12 h23 he))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h12, h23, v, hv, he⟩)))))
      | enq_reg hprev h12 h23 he ih =>
        exact hclosed_step ih (hrel_in_U (.enq_reg hprev h12 h23 he))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, h12, h23, he⟩))))))
      | @peek_skip_val v_bot u A₁ A₂ A₃ hprev h12 h23 he ih =>
        have hu := edge_val_mem_queueHistoryValues he (Or.inr (Or.inl rfl))
        exact hclosed_step ih (hrel_in_U (.peek_skip_val hprev h12 h23 he))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨rfl, rfl, h12, h23, Or.inr (Or.inr ⟨u, hu, Or.inl he⟩)⟩))))))
      | peek_skip_fail hprev h12 h23 he ih =>
        exact hclosed_step ih (hrel_in_U (.peek_skip_fail hprev h12 h23 he))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨rfl, rfl, h12, h23, Or.inl he⟩))))))
      | @deq_skip_val v_bot u A₁ A₂ A₃ hprev h12 h23 he ih =>
        have hu := edge_val_mem_queueHistoryValues he (Or.inr (Or.inr rfl))
        exact hclosed_step ih (hrel_in_U (.deq_skip_val hprev h12 h23 he))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨rfl, rfl, h12, h23, Or.inr (Or.inr ⟨u, hu, Or.inr he⟩)⟩))))))
      | deq_skip_fail hprev h12 h23 he ih =>
        exact hclosed_step ih (hrel_in_U (.deq_skip_fail hprev h12 h23 he))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨rfl, rfl, h12, h23, Or.inr (Or.inl he)⟩))))))
    exact ⟨hc_ctrl, hall hr⟩

/-- **Sharp functionality of `queueIdealTable` (`|M(I₁, I₂)| ≤ 1`)**: for every pair `(I₁, I₂)`,
`idealEnqMultiset I₁ = idealDeqMultiset I₂ + Multiset.ofList (optToList c)` uniquely determines `c`,
so `(queueIdealTable H I₁ I₂).card ≤ 1` (`queue-language-reachability.tex:231-234`). -/
theorem card_queueIdealTable_le_one [DecidableEq V]
    (H : History Id P QueueMethod (Option V) (QueueRet V))
    (I₁ I₂ : Finset (Operation Id P QueueMethod (Option V) (QueueRet V))) :
    (queueIdealTable H I₁ I₂).card ≤ 1 := by
  classical
  have hbalance : ∀ {c : Option V}, QueueIdealRel H c I₁ I₂ →
      idealEnqMultiset I₁ = idealDeqMultiset I₂ + Multiset.ofList (optToList c) := by
    intro c hr
    obtain ⟨_, _, _, ops_α, ops_β, s_α, _, hnd, hmem₂, _, henq₁,
      hm_α, _, hm_non, _⟩ := queueIdealWitness_of_rel hr
    have hnd_α : (ops_α.filter fun o ↦ isEnqOp o.abs).Nodup :=
      ((List.nodup_append.mp hnd).1).filter _
    have henq_eq : idealEnqMultiset I₁ =
        Multiset.ofList (enqVals (ops_α.map Operation.abs)) :=
      idealEnqMultiset_eq_of_filter_eq hnd_α henq₁
    have hdeq_eq : idealDeqMultiset I₂ =
        Multiset.ofList (deqVals (ops_α.map Operation.abs) ++
          deqVals (nonEnq (ops_β.map Operation.abs))) := by
      rw [idealDeqMultiset_eq_of_mem_iff hnd hmem₂, List.map_append, deqVals_append,
        deqVals_nonEnq_eq]
    have hfifo_α := queue_mtr_fifo hm_α
    have hfifo_non := queue_mtr_fifo hm_non
    simp only [List.reverse_nil, List.nil_append] at hfifo_α
    rw [enqVals_nonEnq_eq_nil, List.append_nil] at hfifo_non
    rw [hfifo_non] at hfifo_α
    have hopt_rev : (optToList c).reverse = optToList c := by
      cases c <;> rfl
    rw [hopt_rev, ← List.append_assoc] at hfifo_α
    rw [henq_eq, hdeq_eq, hfifo_α, Multiset.coe_add]
  rw [Finset.card_le_one]
  intro c₁ hc₁ c₂ hc₂
  have hb₁ := hbalance ((mem_queueIdealTable_iff H I₁ I₂ c₁).mp hc₁)
  have hb₂ := hbalance ((mem_queueIdealTable_iff H I₁ I₂ c₂).mp hc₂)
  have hopt_eq : Multiset.ofList (optToList c₁) = Multiset.ofList (optToList c₂) :=
    add_left_cancel (hb₁.symm.trans hb₂)
  cases c₁ with
  | none =>
    cases c₂ with
    | none => rfl
    | some _ =>
      have := congrArg Multiset.card hopt_eq
      simp at this
  | some _ =>
    cases c₂ with
    | none =>
      have := congrArg Multiset.card hopt_eq
      simp at this
    | some _ =>
      simp only [optToList_some, Multiset.coe_singleton, Multiset.singleton_inj] at hopt_eq
      exact congrArg some hopt_eq

/-- Paper's stated upper bound `|M(I₁, I₂)| ≤ k + 1` (`queue-language-reachability.tex:231`),
immediately implied by `card_queueIdealTable_le_one`. -/
theorem card_queueIdealTable_le_procs [DecidableEq P] [DecidableEq V]
    (H : History Id P QueueMethod (Option V) (QueueRet V))
    (I₁ I₂ : Finset (Operation Id P QueueMethod (Option V) (QueueRet V))) :
    (queueIdealTable H I₁ I₂).card ≤ H.procs.card + 1 :=
  (card_queueIdealTable_le_one H I₁ I₂).trans (Nat.le_add_left 1 H.procs.card)

/-- Total number of `(I₁, I₂, c)` triples processed by Algorithm 3's worklist
(`algo/queue-algo.tex:13-19`), bounded by `|(frontierGraph H).nodes|^2` (and hence by
`(H.procs.card + 1) * |(frontierGraph H).nodes|^2`, `queue-language-reachability.tex:234-236`). -/
theorem card_queueSaturatedTriples_le [DecidableEq P] [DecidableEq V]
    (H : History Id P QueueMethod (Option V) (QueueRet V)) :
    (queueSaturatedTriples H).card ≤ (frontierGraph H).nodes.card ^ 2 ∧
    (queueSaturatedTriples H).card ≤
      (H.procs.card + 1) * (frontierGraph H).nodes.card ^ 2 := by
  classical
  let proj (t : QueueTriple Id P V) := (t.1, t.2.1)
  have hinj : Set.InjOn proj (queueSaturatedTriples H : Set (QueueTriple Id P V)) := by
    intro t₁ ht₁ t₂ ht₂ hp
    rcases t₁ with ⟨I₁, I₂, c₁⟩
    rcases t₂ with ⟨J₁, J₂, c₂⟩
    dsimp only [proj] at hp
    have h1 : I₁ = J₁ := (Prod.mk.inj hp).1
    have h2 : I₂ = J₂ := (Prod.mk.inj hp).2
    subst h1 h2
    have hU₁ := queueSaturatedTriples_subset_univ H ht₁
    have hU₂ := queueSaturatedTriples_subset_univ H ht₂
    have hc₁ : c₁ ∈ queueControls H := (Finset.mem_product.mp (Finset.mem_product.mp hU₁).2).2
    have hc₂ : c₂ ∈ queueControls H := (Finset.mem_product.mp (Finset.mem_product.mp hU₂).2).2
    have hm₁ : c₁ ∈ queueIdealTable H I₁ I₂ := by
      dsimp only [queueIdealTable]
      rw [Finset.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _)]
      exact ⟨hc₁, ht₁⟩
    have hm₂ : c₂ ∈ queueIdealTable H I₁ I₂ := by
      dsimp only [queueIdealTable]
      rw [Finset.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _)]
      exact ⟨hc₂, ht₂⟩
    have hle1 := Finset.card_le_one.mp (card_queueIdealTable_le_one H I₁ I₂)
    exact congrArg (fun c ↦ (I₁, I₂, c)) (hle1 c₁ hm₁ c₂ hm₂)
  have himg_sub : (queueSaturatedTriples H).image proj ⊆
      (frontierGraph H).nodes ×ˢ (frontierGraph H).nodes := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    have hU := queueSaturatedTriples_subset_univ H ht
    exact Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp hU).1, (Finset.mem_product.mp (Finset.mem_product.mp hU).2).1⟩
  have hle_sq : (queueSaturatedTriples H).card ≤ (frontierGraph H).nodes.card ^ 2 := by
    calc
      (queueSaturatedTriples H).card
        = ((queueSaturatedTriples H).image proj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((frontierGraph H).nodes ×ˢ (frontierGraph H).nodes).card :=
          Finset.card_le_card himg_sub
      _ = (frontierGraph H).nodes.card ^ 2 := by rw [Finset.card_product]; ring
  refine ⟨hle_sq, hle_sq.trans ?_⟩
  simpa using Nat.mul_le_mul_right ((frontierGraph H).nodes.card ^ 2)
    (Nat.le_add_left 1 H.procs.card)

/-- Cost model `(k + 1) * |N_H|^2` for Algorithm 3 (`queue-language-reachability.tex:234-236`). -/
def queueLinSteps (k numNodes : ℕ) : ℕ :=
  (k + 1) * numNodes ^ 2

/-- **Corollary 6.3 (`cor_6_3_queue_lin_correct`)** (`queue-language-reachability.tex:226-229`):
`queueLin H = true` iff `H` is order-linearizable against `(queueSpec V).seqSpec` (and iff `H` is
point-linearizable under `H.NoEndpointTie`). -/
theorem cor_6_3_queue_lin_correct [DecidableEq V]
    (H : History Id P QueueMethod (Option V) (QueueRet V)) :
    (queueLin H = true ↔ IsOrderLinearizable (queueSpec V).seqSpec H) ∧
    (H.NoEndpointTie → (queueLin H = true ↔ IsPointLinearizable (queueSpec V).seqSpec H)) := by
  have horder : queueLin H = true ↔ IsOrderLinearizable (queueSpec V).seqSpec H := by
    rw [cor_3_2_orderLinearizable_iff_languageReachable, lem_6_2_queue_reachability_correctness]
    dsimp only [queueLin]
    rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
    constructor
    · rintro ⟨I', hI', c, hc⟩
      have hrel := (mem_queueIdealTable_iff H I' H c).mp hc
      exact ⟨I', hI', c, hrel.val_mem, hrel⟩
    · rintro ⟨I', hI', c, _, hrel⟩
      exact ⟨I', hI', c, (mem_queueIdealTable_iff H I' H c).mpr hrel⟩
  refine ⟨horder, fun hnotie ↦ ?_⟩
  rw [isPointLinearizable_iff_isOrderLinearizable hnotie]
  exact horder

/-- **Theorem 6.4 (FPT Linearizability Monitoring for `Queue`)**
(`queue-language-reachability.tex:238-244`):
for any well-formed `Queue` history `H` with `n = H.card` operations and `k = H.procs.card`
processes:
1. `queueLin H = true` iff `H` is order-linearizable against `(queueSpec V).seqSpec` (and iff `H`
   is point-linearizable under `H.NoEndpointTie`);
2. The number of `(I₁, I₂, c)` triples saturated by `queueLin H` is at most
   `|(frontierGraph H).nodes|^2`, and when `H.Nonempty` (`1 ≤ n`),
   `queueLinSteps k |(frontierGraph H).nodes| ≤ 4 * (k + 1) * 2 ^ (2 * k) * n ^ 2`
   (`O(k · 2^{2k} · n^2)`). -/
theorem thm_6_4_queue_fpt [DecidableEq P] [DecidableEq V]
    {H : History Id P QueueMethod (Option V) (QueueRet V)} (hH : H.WellFormed) :
    (queueLin H = true ↔ IsOrderLinearizable (queueSpec V).seqSpec H) ∧
    (H.NoEndpointTie → (queueLin H = true ↔ IsPointLinearizable (queueSpec V).seqSpec H)) ∧
    (queueSaturatedTriples H).card ≤
      queueLinSteps H.procs.card (frontierGraph H).nodes.card ∧
    (H.Nonempty →
      queueLinSteps H.procs.card (frontierGraph H).nodes.card ≤
        4 * (H.procs.card + 1) * 2 ^ (2 * H.procs.card) * H.card ^ 2) := by
  obtain ⟨hord, hpt⟩ := cor_6_3_queue_lin_correct H
  refine ⟨hord, hpt, (card_queueSaturatedTriples_le H).2, fun hne ↦ ?_⟩
  let n := H.card
  let k := H.procs.card
  have hn_pos : 1 ≤ n := Finset.card_pos.mpr hne
  have hN_le : (frontierGraph H).nodes.card ≤ 2 * n * 2 ^ k := by
    have hlem33 := (lem_3_3_frontierGraph_size hH).1
    have hpow : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have hpos_pow : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    have hmul : n * 2 ^ (k - 1) ≤ n * 2 ^ k := Nat.mul_le_mul_left n hpow
    have h1_le : 1 ≤ n * 2 ^ k := Nat.mul_pos hn_pos hpos_pow
    calc
      (frontierGraph H).nodes.card ≤ 1 + n * 2 ^ (k - 1) := hlem33
      _ ≤ n * 2 ^ k + n * 2 ^ k := Nat.add_le_add h1_le hmul
      _ = 2 * n * 2 ^ k := by ring
  have hpow2 : (2 ^ k) ^ 2 = 2 ^ (2 * k) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hsq : (frontierGraph H).nodes.card ^ 2 ≤ 4 * 2 ^ (2 * k) * n ^ 2 := by
    calc
      (frontierGraph H).nodes.card ^ 2 ≤ (2 * n * 2 ^ k) ^ 2 := Nat.pow_le_pow_left hN_le 2
      _ = 4 * (2 ^ k) ^ 2 * n ^ 2 := by ring
      _ = 4 * 2 ^ (2 * k) * n ^ 2 := by rw [hpow2]
  dsimp only [queueLinSteps]
  calc
    (k + 1) * (frontierGraph H).nodes.card ^ 2
      ≤ (k + 1) * (4 * 2 ^ (2 * k) * n ^ 2) := Nat.mul_le_mul_left (k + 1) hsq
    _ = 4 * (k + 1) * 2 ^ (2 * k) * n ^ 2 := by ring

/-- Concrete non-vacuity witness for **Theorem 6.4**: a 2-process concurrent `Queue` history of `4`
overlapping operations (`enq(1)_ok` over `[1, 5]` and `deq()_2` over `[7, 10]` on process `0`,
`enq(2)_ok` over `[2, 4]` and `deq()_1` over `[6, 9]` on process `1` — FIFO order `enq(1), enq(2),
deq()_1, deq()_2`, which would be illegal on a LIFO `Stack`!) accepted by `queueLin`. -/
theorem nonvacuous_queue_fpt_witness :
    ∃ H : History ℕ (Fin 2) QueueMethod (Option ℕ) (QueueRet ℕ),
      H.WellFormed ∧ H.HasPositiveTimes ∧ H.NoEndpointTie ∧ IsQueueHistory H ∧
      H.card = 4 ∧ H.procs.card = 2 ∧ ¬ H.IsSequential ∧
      queueLin H = true ∧
      IsPointLinearizable (queueSpec ℕ).seqSpec H := by
  let o₁ : Operation ℕ (Fin 2) QueueMethod (Option ℕ) (QueueRet ℕ) :=
    ⟨0, 0, .enq, some 1, .ok, 1, 5, by norm_num⟩
  let o₂ : Operation ℕ (Fin 2) QueueMethod (Option ℕ) (QueueRet ℕ) :=
    ⟨1, 1, .enq, some 2, .ok, 2, 4, by norm_num⟩
  let o₃ : Operation ℕ (Fin 2) QueueMethod (Option ℕ) (QueueRet ℕ) :=
    ⟨2, 1, .deq, none, .val 1, 6, 9, by norm_num⟩
  let o₄ : Operation ℕ (Fin 2) QueueMethod (Option ℕ) (QueueRet ℕ) :=
    ⟨3, 0, .deq, none, .val 2, 7, 10, by norm_num⟩
  let H : History ℕ (Fin 2) QueueMethod (Option ℕ) (QueueRet ℕ) := {o₁, o₂, o₃, o₄}
  have hne12 : o₁ ≠ o₂ := fun h ↦ by have := congrArg Operation.id h; simp [o₁, o₂] at this
  have hne13 : o₁ ≠ o₃ := fun h ↦ by have := congrArg Operation.id h; simp [o₁, o₃] at this
  have hne14 : o₁ ≠ o₄ := fun h ↦ by have := congrArg Operation.id h; simp [o₁, o₄] at this
  have hne23 : o₂ ≠ o₃ := fun h ↦ by have := congrArg Operation.id h; simp [o₂, o₃] at this
  have hne24 : o₂ ≠ o₄ := fun h ↦ by have := congrArg Operation.id h; simp [o₂, o₄] at this
  have hne34 : o₃ ≠ o₄ := fun h ↦ by have := congrArg Operation.id h; simp [o₃, o₄] at this
  have hwf : H.WellFormed := by
    refine ⟨fun a ha b hb hid ↦ ?_, fun a ha b hb hne hproc ↦ ?_⟩
    · simp only [H, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; simp [o₁, o₂, o₃, o₄] at hid)
    · simp only [H, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        first | exact False.elim (hne rfl) | (exfalso; simp [o₁, o₂, o₃, o₄] at hproc; done) |
          (norm_num [happensBefore_iff, o₁, o₂, o₃, o₄])
  have hpos : H.HasPositiveTimes := by
    intro o ho
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> norm_num [o₁, o₂, o₃, o₄]
  have hnotie : H.NoEndpointTie := by
    intro a ha b hb
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;> norm_num [o₁, o₂, o₃, o₄]
  have hq : IsQueueHistory H := by
    intro o ho
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact isQueueAlpha_mkEnq 1
    · exact isQueueAlpha_mkEnq 2
    · exact isQueueAlpha_mkDeq 1
    · exact isQueueAlpha_mkDeq 2
  have hlin_ord : IsOrderLinearizable (queueSpec ℕ).seqSpec H := by
    let L : OrderLinearization H :=
      { ops := [o₁, o₂, o₃, o₄]
        nodup := by simp [hne12, hne13, hne14, hne23, hne24, hne34]
        mem_iff := fun x ↦ by simp [H]
        pairwise_not_hb := by
          norm_num [List.pairwise_cons, happensBefore_iff, o₁, o₂, o₃, o₄] }
    refine ⟨L, [], ?_⟩
    change (queueSpec ℕ).lts.MTr [] [mkEnq 1, mkEnq 2, mkDeq 1, mkDeq 2] []
    have htr1 : (queueSpec ℕ).lts.Tr [] (mkEnq 1) [1] := rfl
    have htr2 : (queueSpec ℕ).lts.Tr [1] (mkEnq 2) [2, 1] := rfl
    have htr3 : (queueSpec ℕ).lts.Tr [2, 1] (mkDeq 1) [2] := rfl
    have htr4 : (queueSpec ℕ).lts.Tr [2] (mkDeq 2) [] := rfl
    exact .stepL htr1 (.stepL htr2 (.stepL htr3 (.stepL htr4 .refl)))
  have hlin_pt : IsPointLinearizable (queueSpec ℕ).seqSpec H :=
    (isPointLinearizable_iff_isOrderLinearizable hnotie).mpr hlin_ord
  have hmon : queueLin H = true := (thm_6_4_queue_fpt hwf).1.mpr hlin_ord
  have hnot_seq : ¬ H.IsSequential := by
    rw [History.isSequential_iff_total_happensBefore]
    intro hseq
    rcases hseq o₁ (by simp [H]) o₂ (by simp [H]) with heq | h12 | h21
    · exact hne12 heq
    · norm_num [happensBefore_iff, o₁, o₂] at h12
    · norm_num [happensBefore_iff, o₁, o₂] at h21
  have hprocs_eq : H.procs = {0, 1} := by
    ext p
    rw [History.mem_procs_iff]
    simp only [H, Finset.mem_insert, Finset.mem_singleton]
    rcases p with ⟨_ | _ | n, hn⟩
    · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨o₁, Or.inl rfl, rfl⟩⟩
    · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨o₂, Or.inr (Or.inl rfl), rfl⟩⟩
    · omega
  have hcard_H : H.card = 4 := by simp [H, hne12, hne13, hne14, hne23, hne24, hne34]
  refine ⟨H, hwf, hpos, hnotie, hq, hcard_H, ?_, hnot_seq, hmon, hlin_pt⟩
  rw [hprocs_eq]
  decide

end SaturationAlgorithmAndTheorem64

end Papers.arxiv_2509_05586
