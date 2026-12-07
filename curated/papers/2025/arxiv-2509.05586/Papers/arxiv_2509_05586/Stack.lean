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

public import Mathlib.Computability.ContextFreeGrammar
public import Papers.arxiv_2509_05586.OrderOblivious

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Context-Free Data Types and Stack Grammar (Section 5.1 & Section 5.2 Part 1)

Formalization of Section 5.1 and the `Stack` specification and CNF grammar of Section 5.2 of
*Fixed Parameter Tractable Linearizability Monitoring* (`arXiv:2509.05586`, `stack.tex`,
`algo/stack-algo.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Context-Free Data Types (Definition 5.1), Algorithm 2 (`stackLin`), and Theorem 5.2**:
   `wordsOver`, `IsCFDT`, `stackLin`, `stackLinSteps`, and `thm_5_2_cfdt_fpt`
   (`O(g_H * n^3 * 2^{3k})`).
2. **Figure 1 `Stack` LTS (`stackSpec`) and Reduced Specification (`reducedStackSpec`)**:
   Full sequential specification `stackSpec V`, `reducedStackSpec V`, and proof that `stackSpec V`
   is not an `α`-OODT for any `α` when `|V| ≥ 2` (`not_isAlphaOODT_stackSpec`).
3. **Stack CNF Grammar $\mathcal{C}^{\mathcal{V}}_{\mathsf{stack}}$ and Proposition 5.3**:
   `stackCNFGrammar`, public boundary witness `stack_cfg_language_ne_inter_gamma_star` (for the
   alphabet $\Sigma^{\mathcal{V}_H}_{\mathsf{stack}}$ vs. $\Gamma_H$ distinction on
   `stack.tex:178`), exact language identity `prop_5_3_stack_cfg_language`, intersection identity
   `prop_5_3_stack_cfg_inter_gamma`, frontier-graph reachability equivalence
   `prop_5_3_frontierGraph_reach_iff`, and sub-alphabet-filtered grammar
   `stackCNFGrammarFiltered` (`isContextFree_reducedStackSpec_inter`).
-/

public section

namespace Papers.arxiv_2509_05586

open PaperLib
open PaperLib.IntervalOrder
open PaperLib.FormalLanguage

section CFDTAndTheorem52

variable {Id P M Arg Ret : Type*}

/-- Sub-alphabet Kleene star `Γ* ⊆ α*` (`stack.tex:29-30`). -/
def wordsOver {Alpha : Type*} (Γ : Finset Alpha) : Language Alpha :=
  {w | ∀ a ∈ w, a ∈ Γ}

@[simp]
theorem mem_wordsOver {Alpha : Type*} {Γ : Finset Alpha} {w : List Alpha} :
    w ∈ wordsOver Γ ↔ ∀ a ∈ w, a ∈ Γ :=
  Iff.rfl

/-- **Definition 5.1 (Context-Free Data Type)** (`stack.tex:26-31`): an ADT `D` is a CFDT if for
every finite subset `Γ` of its alphabet, `D.seqSpec ⊓ wordsOver Γ` is a context-free language. -/
def IsCFDT {State Alpha : Type*} (D : ADTSpec State Alpha) : Prop :=
  ∀ Γ : Finset Alpha, (D.seqSpec ⊓ wordsOver Γ).IsContextFree

/-- Every walk in `frontierGraph H` has all of its edge labels in `H.alpha = Γ_H`. -/
theorem frontierWalk_label_mem_wordsOver_alpha [DecidableEq M] [DecidableEq Arg] [DecidableEq Ret]
    {H : History Id P M Arg Ret} {I₁ I₂ : Finset (Operation Id P M Arg Ret)}
    (π : (frontierGraph H).Walk I₁ I₂) :
    π.label ∈ wordsOver H.alpha := by
  rw [mem_wordsOver]
  induction π with
  | nil _ => simp
  | cons he _ ih =>
    intro b hb
    simp only [FinLabeledDigraph.Walk.label_cons, List.mem_cons] at hb
    rcases hb with rfl | hb_rest
    · obtain ⟨o, heo, rfl⟩ := mem_frontierGraph_edges.mp he
      obtain ⟨_, hI₂_id, _, hmem⟩ := mem_idealEdges.mp heo
      have hoH : o ∈ H := (isFinsetIdeal_iff.mp hI₂_id).1 ((hmem o).mpr (Or.inl rfl))
      exact Finset.mem_image_of_mem Operation.abs hoH
    · exact ih b hb_rest

/-- `S`-reachability on `frontierGraph H` coincides with `(S ⊓ wordsOver H.alpha)`-reachability. -/
theorem languageReachable_frontierGraph_inter_alpha
    [DecidableEq M] [DecidableEq Arg] [DecidableEq Ret]
    (S : Language (AbstractOp M Arg Ret)) (H : History Id P M Arg Ret) :
    LanguageReachable (frontierGraph H) S ∅ H ↔
      LanguageReachable (frontierGraph H) (S ⊓ wordsOver H.alpha) ∅ H := by
  rw [languageReachable_iff, languageReachable_iff]
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨π, hπ, frontierWalk_label_mem_wordsOver_alpha π⟩
  · rintro ⟨π, hπ, _⟩
    exact ⟨π, hπ⟩

/-- **Algorithm 2 (`StackLin`)** (`algo/stack-algo.tex:34-71`): dynamic-programming CYK reachability
over `frontierGraph H` ordered by ideal cardinality `Finset.card`. -/
noncomputable def stackLin
    (C : Cslib.ChomskyNormalFormGrammar (AbstractOp M Arg Ret)) [DecidableEq C.NT]
    (H : History Id P M Arg Ret) : Bool := by
  classical
  exact cykDagReach (frontierGraph H) C Finset.card ∅ H

/-- Upper bound `g_H * |N_H|^3` on rule-combination operations performed by Algorithm 2
(`stack.tex:33-45`). -/
def stackLinSteps (grammarSize numNodes : ℕ) : ℕ :=
  grammarSize * numNodes ^ 3

/-- Exactness of `stackLin` against `C.toCFG.language` without `DecidableEq` hypotheses on the
abstract alphabet components. -/
theorem stackLin_eq_true_iff_cfg
    (C : Cslib.ChomskyNormalFormGrammar (AbstractOp M Arg Ret)) [DecidableEq C.NT]
    (H : History Id P M Arg Ret) :
    stackLin C H = true ↔ LanguageReachable (frontierGraph H) C.toCFG.language ∅ H := by
  have hstrict : ∀ e ∈ (frontierGraph H).edges, e.1.card < e.2.2.card := by
    intro e he
    have hg := (isGradedPermDAG_frontierGraph H).grade_edge e he
    omega
  unfold stackLin
  classical
  exact cykDagReach_eq_true_iff (C := C) hstrict ∅ H

/-- Exactness of `stackLin` for any CNF grammar `C` whose language agrees with `S` on
`wordsOver H.alpha`. -/
theorem stackLin_eq_true_iff_languageReachable [DecidableEq M] [DecidableEq Arg] [DecidableEq Ret]
    (S : Language (AbstractOp M Arg Ret))
    (C : Cslib.ChomskyNormalFormGrammar (AbstractOp M Arg Ret)) [DecidableEq C.NT]
    (H : History Id P M Arg Ret)
    (hlang : C.toCFG.language ⊓ wordsOver H.alpha = S ⊓ wordsOver H.alpha) :
    stackLin C H = true ↔ LanguageReachable (frontierGraph H) S ∅ H := by
  rw [stackLin_eq_true_iff_cfg C H, languageReachable_frontierGraph_inter_alpha C.toCFG.language H,
    hlang, ← languageReachable_frontierGraph_inter_alpha S H]

/-- **Theorem 5.2 (FPT Linearizability Monitoring for CFDTs)** (`stack.tex:38-46`): for any ADT `D`,
well-formed history `H` (`n = H.card`, `k = H.procs.card`), and CNF grammar `C` recognizing
`D.seqSpec ⊓ wordsOver H.alpha`, `stackLin C H` decides linearizability of `H` in
`stackLinSteps C.rules.length |(frontierGraph H).nodes| ≤ C.rules.length * (1 + n * 2^(k-1))^3`
steps (and `≤ 8 * C.rules.length * n^3 * 2^(3*k)` when `1 ≤ n`). -/
theorem thm_5_2_cfdt_fpt [DecidableEq P] [DecidableEq M] [DecidableEq Arg] [DecidableEq Ret]
    {State : Type*} (D : ADTSpec State (AbstractOp M Arg Ret))
    {H : History Id P M Arg Ret} (hH : H.WellFormed)
    (C : Cslib.ChomskyNormalFormGrammar (AbstractOp M Arg Ret)) [DecidableEq C.NT]
    (hC : C.toCFG.language = D.seqSpec ⊓ wordsOver H.alpha) :
    (stackLin C H = true ↔ IsOrderLinearizable D.seqSpec H) ∧
    (H.NoEndpointTie → (stackLin C H = true ↔ IsPointLinearizable D.seqSpec H)) ∧
    stackLinSteps C.rules.length (frontierGraph H).nodes.card ≤
      C.rules.length * (1 + H.card * 2 ^ (H.procs.card - 1)) ^ 3 ∧
    (1 ≤ H.card →
      stackLinSteps C.rules.length (frontierGraph H).nodes.card ≤
        8 * C.rules.length * H.card ^ 3 * 2 ^ (3 * H.procs.card)) := by
  have hlang : C.toCFG.language ⊓ wordsOver H.alpha = D.seqSpec ⊓ wordsOver H.alpha := by
    rw [hC, inf_assoc, inf_idem]
  have hreach := stackLin_eq_true_iff_languageReachable D.seqSpec C H hlang
  have horder := hreach.trans (cor_3_2_orderLinearizable_iff_languageReachable D.seqSpec H).symm
  have hpoint : H.NoEndpointTie → (stackLin C H = true ↔ IsPointLinearizable D.seqSpec H) :=
    fun hnotie ↦ hreach.trans (cor_3_2_pointLinearizable_iff_languageReachable hnotie).symm
  have hnodes := (lem_3_3_frontierGraph_size hH).1
  have hcubic : stackLinSteps C.rules.length (frontierGraph H).nodes.card ≤
      C.rules.length * (1 + H.card * 2 ^ (H.procs.card - 1)) ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnodes 3)
  refine ⟨horder, hpoint, hcubic, fun hn ↦ ?_⟩
  have hpow_k : 2 ^ (H.procs.card - 1) ≤ 2 ^ H.procs.card :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have h1_le : 1 ≤ H.card * 2 ^ H.procs.card :=
    Nat.mul_pos hn (Nat.two_pow_pos H.procs.card)
  have hbase : 1 + H.card * 2 ^ (H.procs.card - 1) ≤ 2 * (H.card * 2 ^ H.procs.card) := by
    have := Nat.mul_le_mul_left H.card hpow_k
    omega
  calc
    stackLinSteps C.rules.length (frontierGraph H).nodes.card
      ≤ C.rules.length * (1 + H.card * 2 ^ (H.procs.card - 1)) ^ 3 := hcubic
    _ ≤ C.rules.length * (2 * (H.card * 2 ^ H.procs.card)) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase 3)
    _ = 8 * C.rules.length * H.card ^ 3 * 2 ^ (3 * H.procs.card) := by
      have hpow3 : (2 ^ H.procs.card) ^ 3 = 2 ^ (3 * H.procs.card) := by
        rw [← Nat.pow_mul, Nat.mul_comm]
      calc
        C.rules.length * (2 * (H.card * 2 ^ H.procs.card)) ^ 3
          = C.rules.length * (8 * (H.card ^ 3 * (2 ^ H.procs.card) ^ 3)) := by ring
        _ = 8 * C.rules.length * H.card ^ 3 * 2 ^ (3 * H.procs.card) := by
          rw [hpow3]; ring

end CFDTAndTheorem52

section StackSpecification

/-- Return values of Figure 1 `Stack` (`prelim.tex:161-175`). -/
inductive StackRet (V : Type*) where
  | ok
  | fail
  | val (v : V)
  deriving DecidableEq

/-- Abbreviated abstract operation type `Σ_stack` over value domain `V`. -/
abbrev StackAlpha (V : Type*) := AbstractOp StackMethod (Option V) (StackRet V)

/-- Abstract `push(v)_ok` operation (`prelim.tex:167-173`). -/
@[expose]
def mkPush {V : Type*} (v : V) : StackAlpha V := ⟨.push, some v, .ok⟩

/-- Abstract successful `pop()_v` operation (`prelim.tex:167-173`). -/
@[expose]
def mkPop {V : Type*} (v : V) : StackAlpha V := ⟨.pop, none, .val v⟩

/-- Abstract successful `peek()_v` operation (`prelim.tex:167-173`). -/
@[expose]
def mkPeek {V : Type*} (v : V) : StackAlpha V := ⟨.peek, none, .val v⟩

/-- Abstract failed `pop()_fail` operation on an empty stack (`prelim.tex:167-173`). -/
@[expose]
def mkPopFail {V : Type*} : StackAlpha V := ⟨.pop, none, .fail⟩

/-- Abstract failed `peek()_fail` operation on an empty stack (`prelim.tex:167-173`). -/
@[expose]
def mkPeekFail {V : Type*} : StackAlpha V := ⟨.peek, none, .fail⟩

/-- Sequential specification `stackSpec V` of `Stack` from Figure 1 (`prelim.tex:161-175`), with
top of stack at the right end (`s' = s ++ [v]`). -/
@[expose]
def stackSpec (V : Type*) : ADTSpec (List V) (StackAlpha V) where
  lts :=
    { Tr := fun s op s' ↦
        match op.method, op.arg, op.ret with
        | .push, some v, .ok => s' = s ++ [v]
        | .pop, none, .val v => s = s' ++ [v]
        | .peek, none, .val v => s' = s ∧ ∃ s'', s = s'' ++ [v]
        | .pop, none, .fail => s = [] ∧ s' = []
        | .peek, none, .fail => s = [] ∧ s' = []
        | _, _, _ => False }
  init := []

@[simp] theorem mkPush_method {V : Type*} (v : V) : (mkPush v).method = .push := rfl
@[simp] theorem mkPush_arg {V : Type*} (v : V) : (mkPush v).arg = some v := rfl
@[simp] theorem mkPush_ret {V : Type*} (v : V) : (mkPush v).ret = .ok := rfl
@[simp] theorem mkPop_method {V : Type*} (v : V) : (mkPop v).method = .pop := rfl
@[simp] theorem mkPop_arg {V : Type*} (v : V) : (mkPop v).arg = none := rfl
@[simp] theorem mkPop_ret {V : Type*} (v : V) : (mkPop v).ret = .val v := rfl
@[simp] theorem mkPeek_method {V : Type*} (v : V) : (mkPeek v).method = .peek := rfl
@[simp] theorem mkPeek_arg {V : Type*} (v : V) : (mkPeek v).arg = none := rfl
@[simp] theorem mkPeek_ret {V : Type*} (v : V) : (mkPeek v).ret = .val v := rfl
@[simp] theorem mkPopFail_ret {V : Type*} : (mkPopFail : StackAlpha V).ret = .fail := rfl
@[simp] theorem mkPeekFail_ret {V : Type*} : (mkPeekFail : StackAlpha V).ret = .fail := rfl

@[simp]
theorem mkPush_inj {V : Type*} {v₁ v₂ : V} : mkPush v₁ = mkPush v₂ ↔ v₁ = v₂ := by
  constructor
  · intro h; exact Option.some.inj (congrArg AbstractOp.arg h)
  · rintro rfl; rfl

@[simp]
theorem mkPop_inj {V : Type*} {v₁ v₂ : V} : mkPop v₁ = mkPop v₂ ↔ v₁ = v₂ := by
  constructor
  · intro h; exact StackRet.val.inj (congrArg AbstractOp.ret h)
  · rintro rfl; rfl

@[simp]
theorem mkPeek_inj {V : Type*} {v₁ v₂ : V} : mkPeek v₁ = mkPeek v₂ ↔ v₁ = v₂ := by
  constructor
  · intro h; exact StackRet.val.inj (congrArg AbstractOp.ret h)
  · rintro rfl; rfl

@[simp]
theorem mkPush_ne_mkPeek {V : Type*} (v₁ v₂ : V) : mkPush v₁ ≠ mkPeek v₂ := by
  intro h; have := congrArg AbstractOp.method h; simp at this

@[simp]
theorem mkPeek_ne_mkPush {V : Type*} (v₁ v₂ : V) : mkPeek v₁ ≠ mkPush v₂ := by
  intro h; have := congrArg AbstractOp.method h; simp at this

/-- Characterization of transitions in `stackSpec V`. -/
theorem stackSpec_tr_iff {V : Type*} {s s' : List V} {op : StackAlpha V} :
    (stackSpec V).lts.Tr s op s' ↔
      match op.method, op.arg, op.ret with
      | .push, some v, .ok => s' = s ++ [v]
      | .pop, none, .val v => s = s' ++ [v]
      | .peek, none, .val v => s' = s ∧ ∃ s'', s = s'' ++ [v]
      | .pop, none, .fail => s = [] ∧ s' = []
      | .peek, none, .fail => s = [] ∧ s' = []
      | _, _, _ => False :=
  Iff.rfl

@[simp]
theorem stackSpec_tr_mkPush {V : Type*} {s s' : List V} {v : V} :
    (stackSpec V).lts.Tr s (mkPush v) s' ↔ s' = s ++ [v] :=
  Iff.rfl

@[simp]
theorem stackSpec_tr_mkPop {V : Type*} {s s' : List V} {v : V} :
    (stackSpec V).lts.Tr s (mkPop v) s' ↔ s = s' ++ [v] :=
  Iff.rfl

@[simp]
theorem stackSpec_tr_mkPeek {V : Type*} {s s' : List V} {v : V} :
    (stackSpec V).lts.Tr s (mkPeek v) s' ↔ s' = s ∧ ∃ s'', s = s'' ++ [v] :=
  Iff.rfl

@[simp]
theorem stackSpec_tr_mkPopFail {V : Type*} {s s' : List V} :
    (stackSpec V).lts.Tr s mkPopFail s' ↔ s = [] ∧ s' = [] :=
  Iff.rfl

@[simp]
theorem stackSpec_tr_mkPeekFail {V : Type*} {s s' : List V} :
    (stackSpec V).lts.Tr s mkPeekFail s' ↔ s = [] ∧ s' = [] :=
  Iff.rfl

instance instDeterministicStackSpec (V : Type*) : (stackSpec V).lts.Deterministic where
  deterministic s op s₁ s₂ h₁ h₂ := by
    unfold stackSpec at h₁ h₂
    rcases op with ⟨m, arg, ret⟩
    cases m <;> cases arg <;> cases ret <;> try exact False.elim h₁
    · exact h₁.trans h₂.symm
    · exact h₁.2.trans h₂.2.symm
    · exact List.append_inj_left' (h₁.symm.trans h₂) rfl
    · exact h₁.2.trans h₂.2.symm
    · exact h₁.1.trans h₂.1.symm

/-- `stackSpec V` is NOT an `α`-OODT for any `α : ℕ` whenever `V` has two distinct values
`v₁ ≠ v₂` (`stack.tex:7-10`). -/
theorem not_isAlphaOODT_stackSpec {V : Type*} {v₁ v₂ : V} (hne : v₁ ≠ v₂) (α : ℕ) :
    ¬ IsAlphaOODT α (stackSpec V) := by
  rcases Nat.eq_zero_or_pos α with rfl | hα_pos
  · rw [isAlphaOODT_iff]
    exact not_isAlphaOrderOblivious_zero (stackSpec V).seqSpec
  rw [isAlphaOODT_iff, isAlphaOrderOblivious_iff_fin]
  rintro ⟨A, q₀, hA⟩
  rw [isAutomatonOrderOblivious_iff] at hA
  let w (i : Fin (α + 1)) : List (StackAlpha V) :=
    List.replicate i.val (mkPush v₁) ++ [mkPush v₂] ++ List.replicate (α - i.val) (mkPush v₁)
  let st (i : Fin (α + 1)) : List V :=
    List.replicate i.val v₁ ++ [v₂] ++ List.replicate (α - i.val) v₁
  have hpush_rep : ∀ (m : ℕ) (x : V) (base : List V),
      (stackSpec V).lts.MTr base (List.replicate m (mkPush x)) (base ++ List.replicate m x) := by
    intro m x
    induction m with
    | zero =>
      intro base
      rw [List.replicate_zero, List.replicate_zero, List.append_nil]
      exact .refl
    | succ k ih =>
      intro base
      rw [List.replicate_succ]
      have h1 : (stackSpec V).lts.Tr base (mkPush x) (base ++ [x]) := rfl
      have h2 := ih (base ++ [x])
      have heq : (base ++ [x]) ++ List.replicate k x = base ++ List.replicate (k + 1) x := by
        rw [List.append_assoc]; simp [List.replicate_succ]
      rw [heq] at h2
      exact .stepL h1 h2
  have hw_mtr : ∀ i : Fin (α + 1), (stackSpec V).lts.MTr [] (w i) (st i) := by
    intro i
    have h1 := hpush_rep i.val v₁ []
    simp only [List.nil_append] at h1
    have h2 : (stackSpec V).lts.MTr (List.replicate i.val v₁) [mkPush v₂]
        (List.replicate i.val v₁ ++ [v₂]) := .stepL rfl .refl
    have h3 := hpush_rep (α - i.val) v₁ (List.replicate i.val v₁ ++ [v₂])
    exact (h1.comp (stackSpec V).lts h2).comp (stackSpec V).lts h3
  have hw_perm : ∀ i : Fin (α + 1), (w i).Perm (mkPush v₂ :: List.replicate α (mkPush v₁)) := by
    intro i
    have hsplit : List.replicate α (mkPush v₁) =
        List.replicate i.val (mkPush v₁) ++ List.replicate (α - i.val) (mkPush v₁) := by
      rw [← List.replicate_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
    dsimp only [w]
    rw [List.append_assoc, hsplit]
    exact List.perm_middle
  have hnot_inj : ¬ Function.Injective (fun i : Fin (α + 1) ↦ A.mtr q₀ (w i)) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hle
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, hmtr_eq, hij_ne⟩ := hnot_inj
  have hind := hA ⟨st i, hw_mtr i⟩ ⟨st j, hw_mtr j⟩ ((hw_perm i).trans (hw_perm j).symm) hmtr_eq
  have hst_ne : st i ≠ st j := by
    intro hst_eq
    have hgi : (st i)[i.val]? = some v₂ := by
      dsimp only [st]
      rw [List.append_assoc, List.getElem?_append_right (by simp)]
      simp
    have hgj : (st j)[i.val]? = some v₁ := by
      dsimp only [st]
      rcases lt_trichotomy i.val j.val with hlt | heq_val | hgt
      · rw [List.append_assoc, List.getElem?_append_left (by simp; omega)]
        rw [List.getElem?_replicate]
        simp [hlt]
      · exact False.elim (hij_ne (Fin.ext heq_val))
      · rw [List.getElem?_append_right (by simp; omega)]
        have hlt_sub : i.val - (j.val + 1) < α - j.val := by
          have hi := i.isLt
          omega
        have hlen_pre : (List.replicate j.val v₁ ++ [v₂]).length = j.val + 1 := by simp
        rw [hlen_pre, List.getElem?_replicate]
        simp [hlt_sub]
    rw [hst_eq, hgj] at hgi
    exact hne (Option.some.inj hgi)
  have hpop_all : ∀ l : List V, (stackSpec V).lts.MTr l (l.reverse.map mkPop) [] := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact .refl
    | append_singleton init last ih =>
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
      exact .stepL rfl ih
  have hpop_unique : ∀ {s₁ s₂ : List V},
      (stackSpec V).lts.MTr s₂ (s₁.reverse.map mkPop) [] →
      s₂.length = s₁.length → s₂ = s₁ := by
    intro s₁
    induction s₁ using List.reverseRecOn with
    | nil =>
      intro s₂ _ hlen
      exact List.eq_nil_of_length_eq_zero hlen
    | append_singleton init last ih =>
      intro s₂ hm hlen
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons] at hm
      cases hm with
      | stepL htr hm_rest =>
        have hs₂ : s₂ = _ ++ [last] := htr
        rw [hs₂] at hlen ⊢
        simp only [List.length_append, List.length_singleton] at hlen
        exact congrArg (· ++ [last]) (ih hm_rest (by omega))
  let suffix : List (StackAlpha V) := (st i).reverse.map mkPop ++ [mkPopFail]
  have hin_i : w i ++ suffix ∈ (stackSpec V).seqSpec := by
    have hm1 := (hw_mtr i).comp (stackSpec V).lts (hpop_all (st i))
    have hm2 : (stackSpec V).lts.MTr [] [mkPopFail] [] := .stepL ⟨rfl, rfl⟩ .refl
    have hcomp := hm1.comp (stackSpec V).lts hm2
    rw [List.append_assoc] at hcomp
    exact ⟨[], hcomp⟩
  have hin_j : w j ++ suffix ∈ (stackSpec V).seqSpec :=
    ((indistinguishable_iff.mp hind) suffix).mp hin_i
  obtain ⟨_, hm_j⟩ := hin_j
  obtain ⟨s_mid, hm_w, hm_suf⟩ := hm_j.split
  have hmid_eq : s_mid = st j := Cslib.LTS.Deterministic.eq_of_mTr hm_w (hw_mtr j)
  subst hmid_eq
  obtain ⟨s_after, hm_pops, hm_fail⟩ := hm_suf.split
  cases hm_fail with
  | stepL htr_fail _ =>
    have hafter_nil : s_after = [] := htr_fail.1
    subst hafter_nil
    have hlen_eq : (st j).length = (st i).length := by
      have hi := i.isLt
      have hj := j.isLt
      simp only [st, List.length_append, List.length_replicate, List.length_singleton]
      omega
    exact hst_ne (hpop_unique hm_pops hlen_eq).symm

/-- Reduced stack specification `T̂_stack` (`stack.tex:109-112`): non-empty, well-matched
(`[] →* []`), fail-free stack traces. -/
def reducedStackSpec (V : Type*) : Language (StackAlpha V) :=
  {w | w ≠ [] ∧ (stackSpec V).lts.MTr [] w [] ∧ ∀ op ∈ w, op.ret ≠ .fail}

@[simp]
theorem mem_reducedStackSpec {V : Type*} {w : List (StackAlpha V)} :
    w ∈ reducedStackSpec V ↔
      w ≠ [] ∧ (stackSpec V).lts.MTr [] w [] ∧ ∀ op ∈ w, op.ret ≠ .fail :=
  Iff.rfl

/-- Every word in `reducedStackSpec V` belongs to `(stackSpec V).seqSpec`. -/
theorem reducedStackSpec_le_seqSpec (V : Type*) :
    reducedStackSpec V ≤ (stackSpec V).seqSpec :=
  fun _ hw ↦ ⟨[], hw.2.1⟩

end StackSpecification

section StackCNFGrammar

variable {V : Type*}

/-- Stack sub-alphabet `Σ^Vals_stack = {push(v)_ok, pop()_v, peek()_v | v ∈ Vals}`
(`stack.tex:116`). -/
def stackAlphabet [DecidableEq V] (Vals : Finset V) : Finset (StackAlpha V) :=
  Vals.biUnion fun v ↦ {mkPush v, mkPop v, mkPeek v}

@[simp]
theorem mem_stackAlphabet [DecidableEq V] {Vals : Finset V} {op : StackAlpha V} :
    op ∈ stackAlphabet Vals ↔
      ∃ v ∈ Vals, op = mkPush v ∨ op = mkPop v ∨ op = mkPeek v := by
  simp only [stackAlphabet, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]

/-- Active values `Vals_H` mentioned in a stack history `H`. -/
def stackHistoryValues {Id P : Type*} [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) : Finset V :=
  H.biUnion fun o ↦
    (match o.arg with | some v => {v} | none => ∅) ∪
    (match o.ret with | .val v => {v} | _ => ∅)

/-- Finite `Type 0` non-terminal alphabet `{S_ε, S_{v_i}, S_{push(v_i)}, S_{peek(v_i)}}` indexed by
`i : Fin n` (`n = Vals.card`), keeping the value domain `V : Type*` universe-polymorphic
(`stack.tex:119`). -/
inductive StackNTIdx (n : ℕ) : Type where
  | eps
  | track (i : Fin n)
  | pushNT (i : Fin n)
  | peekNT (i : Fin n)
  deriving DecidableEq, Fintype

/-- Non-terminal type of `stackCNFGrammar Vals`. -/
abbrev StackNT (Vals : Finset V) : Type :=
  StackNTIdx Vals.card

/-- Canonical `i`-th element of `Vals` (`i : Fin Vals.card`). -/
noncomputable def stackNTVal (Vals : Finset V) (i : Fin Vals.card) : V :=
  Vals.toList[i.val]'(by rw [Finset.length_toList]; exact i.isLt)

theorem stackNTVal_mem (Vals : Finset V) (i : Fin Vals.card) :
    stackNTVal Vals i ∈ Vals :=
  Finset.mem_toList.mp (List.getElem_mem (by rw [Finset.length_toList]; exact i.isLt))

theorem stackNTVal_injective (Vals : Finset V) :
    Function.Injective (stackNTVal Vals) := by
  intro i j h
  apply Fin.ext
  exact (Finset.nodup_toList Vals).getElem_inj_iff.mp h

theorem exists_stackNTVal_eq {Vals : Finset V} {v : V} (hv : v ∈ Vals) :
    ∃ i : Fin Vals.card, stackNTVal Vals i = v := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hv)
  exact ⟨⟨k, Finset.length_toList Vals ▸ hk⟩, hget⟩

/-- Chomsky Normal Form grammar `C^Vals_stack` (`stack.tex:117-166`). -/
noncomputable abbrev stackCNFGrammar (Vals : Finset V) :
    Cslib.ChomskyNormalFormGrammar (StackAlpha V) where
  NT := StackNT Vals
  initial := .eps
  rules :=
    .node .eps .eps .eps ::
      (List.finRange Vals.card).flatMap fun i ↦
        let v := stackNTVal Vals i
        [ .node .eps (.pushNT i) (.track i),
          .node (.track i) (.peekNT i) (.track i),
          .node (.track i) .eps (.track i),
          .leaf (.track i) (mkPop v),
          .leaf (.pushNT i) (mkPush v),
          .leaf (.peekNT i) (mkPeek v) ]
  nilRule := false
  initial_notMem_output := by simp

/-- Rule-count bound `|rules(C^Vals_stack)| = 1 + 6 * |Vals|`. -/
theorem length_stackCNFGrammar_rules (Vals : Finset V) :
    (stackCNFGrammar Vals).rules.length = 1 + 6 * Vals.card := by
  let stepRules (i : Fin Vals.card) :
      List (Cslib.ChomskyNormalFormRule (StackAlpha V) (StackNT Vals)) :=
    let v := stackNTVal Vals i
    [ .node .eps (.pushNT i) (.track i),
      .node (.track i) (.peekNT i) (.track i),
      .node (.track i) .eps (.track i),
      .leaf (.track i) (mkPop v),
      .leaf (.pushNT i) (mkPush v),
      .leaf (.peekNT i) (mkPeek v) ]
  have hflat : ∀ l : List (Fin Vals.card), (l.flatMap stepRules).length = 6 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ xs ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
      dsimp only [stepRules]
      simp only [List.length_cons, List.length_nil]
      omega
  change ((List.finRange Vals.card).flatMap stepRules).length + 1 = 1 + 6 * Vals.card
  rw [hflat, List.length_finRange]
  omega

/-- Exact characterization of the rules of `stackCNFGrammar Vals`. -/
theorem mem_stackCNFGrammar_rules {Vals : Finset V}
    {r : Cslib.ChomskyNormalFormRule (StackAlpha V) (StackNT Vals)} :
    r ∈ (stackCNFGrammar Vals).rules ↔
      r = .node .eps .eps .eps ∨
      ∃ i : Fin Vals.card,
        let v := stackNTVal Vals i
        r = .node .eps (.pushNT i) (.track i) ∨
        r = .node (.track i) (.peekNT i) (.track i) ∨
        r = .node (.track i) .eps (.track i) ∨
        r = .leaf (.track i) (mkPop v) ∨
        r = .leaf (.pushNT i) (mkPush v) ∨
        r = .leaf (.peekNT i) (mkPeek v) := by
  dsimp only [stackCNFGrammar]
  rw [List.mem_cons, List.mem_flatMap]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨i, _, hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    exact ⟨i, hmem⟩
  · rintro ⟨i, hmem⟩
    refine ⟨i, List.mem_finRange i, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hmem

/-- Semantic specification `TrackSemantics Vals v w` of non-terminal `S_v`. -/
@[expose]
def TrackSemantics [DecidableEq V] (Vals : Finset V) (v : V) (w : List (StackAlpha V)) : Prop :=
  w ≠ [] ∧
  w ∈ wordsOver (stackAlphabet Vals) ∧
  (∀ base : List V, (stackSpec V).lts.MTr (base ++ [v]) w base) ∧
  ∃ w₀ : List (StackAlpha V), w = w₀ ++ [mkPop v] ∧ (stackSpec V).lts.MTr [v] w₀ [v]

/-- Characterization of `TrackSemantics Vals v w`. -/
theorem trackSemantics_iff [DecidableEq V] {Vals : Finset V} {v : V} {w : List (StackAlpha V)} :
    TrackSemantics Vals v w ↔
      w ≠ [] ∧
      w ∈ wordsOver (stackAlphabet Vals) ∧
      (∀ base : List V, (stackSpec V).lts.MTr (base ++ [v]) w base) ∧
      ∃ w₀ : List (StackAlpha V), w = w₀ ++ [mkPop v] ∧ (stackSpec V).lts.MTr [v] w₀ [v] :=
  Iff.rfl

/-- Soundness of derivations from every non-terminal of `stackCNFGrammar Vals`. -/
theorem stackCNFGrammar_derives_sound [DecidableEq V] {Vals : Finset V} :
    ∀ (n : ℕ) (nt : StackNT Vals) (w : List (StackAlpha V)),
      w.length = n →
      (stackCNFGrammar Vals).toCFG.Derives [.nonterminal nt] (w.map .terminal) →
      w ∈ wordsOver (stackAlphabet Vals) ∧
      match nt with
      | .eps => w ≠ [] ∧ ∀ base : List V, (stackSpec V).lts.MTr base w base
      | .track i => TrackSemantics Vals (stackNTVal Vals i) w
      | .pushNT i => w = [mkPush (stackNTVal Vals i)]
      | .peekNT i => w = [mkPeek (stackNTVal Vals i)] := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro nt w hlen hder
    have hne : w ≠ [] := by
      intro hnil
      subst hnil
      have := ((stackCNFGrammar Vals).derives_nil_iff (A := nt)).mp hder
      simp [stackCNFGrammar] at this
    rcases ((stackCNFGrammar Vals).derives_iff_of_ne_nil hne).mp hder with
      ⟨a, rfl, hleaf⟩ | ⟨B₁, B₂, w₁, w₂, hnode, hw₁, hw₂, rfl, hder₁, hder₂⟩
    · rcases mem_stackCNFGrammar_rules.mp hleaf with h0 | ⟨i, h1 | h2 | h3 | h4 | h5 | h6⟩
      · cases h0
      · cases h1
      · cases h2
      · cases h3
      · cases h4
        have hw_mem : [mkPop (stackNTVal Vals i)] ∈ wordsOver (stackAlphabet Vals) := by
          rw [mem_wordsOver]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
          exact mem_stackAlphabet.mpr ⟨_, stackNTVal_mem Vals i, Or.inr (Or.inl rfl)⟩
        exact ⟨hw_mem, by simp, hw_mem, fun base ↦ .stepL rfl .refl, [], rfl, .refl⟩
      · cases h5
        refine ⟨?_, rfl⟩
        rw [mem_wordsOver]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
        exact mem_stackAlphabet.mpr ⟨_, stackNTVal_mem Vals i, Or.inl rfl⟩
      · cases h6
        refine ⟨?_, rfl⟩
        rw [mem_wordsOver]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
        exact mem_stackAlphabet.mpr ⟨_, stackNTVal_mem Vals i, Or.inr (Or.inr rfl)⟩
    · have hlen₁ : w₁.length < n := by
        have := List.length_pos_iff_ne_nil.mpr hw₂
        simp only [List.length_append] at hlen; omega
      have hlen₂ : w₂.length < n := by
        have := List.length_pos_iff_ne_nil.mpr hw₁
        simp only [List.length_append] at hlen; omega
      obtain ⟨hmem₁, hsem₁⟩ := ih w₁.length hlen₁ B₁ w₁ rfl hder₁
      obtain ⟨hmem₂, hsem₂⟩ := ih w₂.length hlen₂ B₂ w₂ rfl hder₂
      have hmem_app : w₁ ++ w₂ ∈ wordsOver (stackAlphabet Vals) := by
        rw [mem_wordsOver] at hmem₁ hmem₂ ⊢
        intro x hx
        rcases List.mem_append.mp hx with hx₁ | hx₂
        · exact hmem₁ x hx₁
        · exact hmem₂ x hx₂
      refine ⟨hmem_app, ?_⟩
      rcases mem_stackCNFGrammar_rules.mp hnode with h0 | ⟨i, h1 | h2 | h3 | h4 | h5 | h6⟩
      · cases h0
        exact ⟨by simp [hw₁], fun base ↦ (hsem₁.2 base).comp (stackSpec V).lts (hsem₂.2 base)⟩
      · cases h1
        subst hsem₁
        exact ⟨by simp, fun base ↦ .stepL rfl (hsem₂.2.2.1 base)⟩
      · cases h2
        subst hsem₁
        obtain ⟨_, _, hbase₂, w₀, hw₂_eq, hm₀⟩ := hsem₂
        refine ⟨by simp, hmem_app, fun base ↦ ?_, mkPeek (stackNTVal Vals i) :: w₀,
          by simp [hw₂_eq], ?_⟩
        · exact .stepL ⟨rfl, base, rfl⟩ (hbase₂ base)
        · exact .stepL ⟨rfl, [], rfl⟩ hm₀
      · cases h3
        obtain ⟨_, hbase₁⟩ := hsem₁
        obtain ⟨_, _, hbase₂, w₀, hw₂_eq, hm₀⟩ := hsem₂
        refine ⟨by simp [hw₁], hmem_app,
          fun base ↦ (hbase₁ (base ++ [stackNTVal Vals i])).comp (stackSpec V).lts (hbase₂ base),
          w₁ ++ w₀, by simp [hw₂_eq, List.append_assoc],
          (hbase₁ [stackNTVal Vals i]).comp (stackSpec V).lts hm₀⟩
      · cases h4
      · cases h5
      · cases h6

/-- First-hit decomposition along any deterministic stack multi-step run. -/
private theorem stack_mtr_first_hit (P : List V → Prop) :
    ∀ {s₀ s_end : List V} {u : List (StackAlpha V)},
      (stackSpec V).lts.MTr s₀ u s_end → P s_end →
      ∃ (p s : List (StackAlpha V)) (mid : List V),
        u = p ++ s ∧
        (stackSpec V).lts.MTr s₀ p mid ∧ P mid ∧
        (stackSpec V).lts.MTr mid s s_end ∧
        ∀ (p₁ p₂ : List (StackAlpha V)) (m : List V),
          p = p₁ ++ p₂ → p₂ ≠ [] → (stackSpec V).lts.MTr s₀ p₁ m → ¬ P m := by
  intro s₀ s_end u hm hP_end
  induction hm with
  | @refl st =>
    refine ⟨[], [], st, rfl, .refl, hP_end, .refl, ?_⟩
    intro p₁ p₂ _ hnil hp₂ _
    exact False.elim (hp₂ (List.append_eq_nil_iff.mp hnil.symm).2)
  | @stepL s₁ op s₂ rest s₃ htr hm_rest ih =>
    by_cases hP₀ : P s₁
    · refine ⟨[], op :: rest, s₁, rfl, .refl, hP₀, .stepL htr hm_rest, ?_⟩
      intro p₁ p₂ _ hnil hp₂ _
      exact False.elim (hp₂ (List.append_eq_nil_iff.mp hnil.symm).2)
    · obtain ⟨p₀, s, mid, hrest_eq, hm_p₀, hP_mid, hm_s, hmin⟩ := ih hP_end
      refine ⟨op :: p₀, s, mid, by simp [hrest_eq], .stepL htr hm_p₀, hP_mid, hm_s, ?_⟩
      intro p₁ p₂ m hcons hp₂ hm_p₁
      cases p₁ with
      | nil =>
        have hm_eq := Cslib.LTS.MTr.nil_eq (stackSpec V).lts hm_p₁
        subst hm_eq
        exact hP₀
      | cons b p₁' =>
        simp only [List.cons_append, List.cons.injEq] at hcons
        rcases hcons with ⟨hb, hp₀_eq⟩
        subst hb
        cases hm_p₁ with
        | stepL htr' hm_p₁' =>
          have hs₂_eq := Cslib.LTS.Deterministic.eq_of_tr htr htr'
          subst hs₂_eq
          exact hmin p₁' p₂ m hp₀_eq hp₂ hm_p₁'

/-- Every single transition `(stackSpec V).lts.Tr u op v` changes stack height by at most `1`. -/
private theorem stack_tr_length_step {u v : List V} {op : StackAlpha V}
    (htr : (stackSpec V).lts.Tr u op v) :
    u.length ≤ v.length + 1 ∧ v.length ≤ u.length + 1 := by
  unfold stackSpec at htr
  rcases op with ⟨m, arg, ret⟩
  cases m <;> cases arg <;> cases ret <;> try exact False.elim htr
  · subst htr; simp; omega
  · simp [htr.1, htr.2]
  · subst htr; simp; omega
  · simp [htr.1, htr.2]
  · simp [htr.1]

/-- Strip a protected bottom element `[v]` when every starting state along `p` has non-empty
suffix `t ≠ []`. -/
private theorem stack_mtr_strip_bottom_nonempty (v : V) :
    ∀ {p : List (StackAlpha V)} {t₀ t₁ : List V},
      (stackSpec V).lts.MTr ([v] ++ t₀) p ([v] ++ t₁) →
      (∀ (p₁ p₂ : List (StackAlpha V)) (m : List V),
        p = p₁ ++ p₂ → p₂ ≠ [] → (stackSpec V).lts.MTr ([v] ++ t₀) p₁ m → 2 ≤ m.length) →
      (stackSpec V).lts.MTr t₀ p t₁ := by
  intro p
  induction p with
  | nil =>
    intro t₀ t₁ hm _
    have heq := Cslib.LTS.MTr.nil_eq (stackSpec V).lts hm
    simp only [List.singleton_append, List.cons.injEq] at heq
    rw [heq.2]
    exact .refl
  | cons op rest ih =>
    intro t₀ t₁ hm hge2
    have ht₀_len : 1 ≤ t₀.length := by
      have h2 := hge2 [] (op :: rest) ([v] ++ t₀) rfl (by simp) .refl
      simp only [List.singleton_append, List.length_cons] at h2
      omega
    cases hm with
    | @stepL _ _ s₁ _ _ htr hm_rest =>
      have hs₁_bot : ∃ tm : List V, s₁ = [v] ++ tm ∧ (stackSpec V).lts.Tr t₀ op tm := by
        unfold stackSpec at htr ⊢
        rcases op with ⟨m, arg, ret⟩
        cases m <;> cases arg <;> cases ret <;> try exact False.elim htr
        · rename_i x
          exact ⟨t₀ ++ [x], by rw [htr, List.append_assoc], rfl⟩
        · cases htr.1
        · rename_i x
          have hs₁_ne : s₁ ≠ [] := by
            intro hnil
            have htr_eq : [v] ++ t₀ = s₁ ++ [x] := htr
            rw [hnil] at htr_eq
            have hlen := congrArg List.length htr_eq
            simp only [List.singleton_append, List.length_cons, List.nil_append,
              List.length_nil] at hlen
            omega
          rcases s₁ with _ | ⟨b, btl⟩
          · exact False.elim (hs₁_ne rfl)
          · simp only [List.cons_append, List.cons.injEq] at htr
            exact ⟨btl, by simp [htr.1], htr.2⟩
        · cases htr.1
        · rename_i x
          rcases htr with ⟨rfl, s'', hs''⟩
          refine ⟨t₀, rfl, rfl, ?_⟩
          rcases t₀.eq_nil_or_concat with hnil | ⟨init_t, last_t, hconcat⟩
          · simp [hnil] at ht₀_len
          · rw [List.concat_eq_append] at hconcat
            have hlast : last_t = x := by
              have heq_app : ([v] ++ init_t) ++ [last_t] = s'' ++ [x] := by
                rw [List.append_assoc, ← hconcat, hs'']
              exact List.singleton_injective (List.append_inj_right' heq_app rfl)
            subst hlast
            exact ⟨init_t, hconcat⟩
      obtain ⟨tm, rfl, htr_strip⟩ := hs₁_bot
      refine .stepL htr_strip (ih hm_rest fun p₁ p₂ m hps hp₂ hm_p₁ ↦ ?_)
      exact hge2 (op :: p₁) p₂ m (by simp [hps]) hp₂ (.stepL htr hm_p₁)

/-- If `[v] ++ t₀` runs along `p` without ever visiting `[]`, then `[v]` remains at the bottom of
the resulting stack state `m`. -/
private theorem stack_mtr_bottom_preserved (v : V) :
    ∀ {p : List (StackAlpha V)} {t₀ m : List V},
      (stackSpec V).lts.MTr ([v] ++ t₀) p m →
      (∀ (p₁ p₂ : List (StackAlpha V)) (m' : List V),
        p = p₁ ++ p₂ → (stackSpec V).lts.MTr ([v] ++ t₀) p₁ m' → m' ≠ []) →
      ∃ t₁ : List V, m = [v] ++ t₁ := by
  intro p
  induction p with
  | nil =>
    intro t₀ m hm _
    have heq := Cslib.LTS.MTr.nil_eq (stackSpec V).lts hm
    exact ⟨t₀, heq.symm⟩
  | cons op rest ih =>
    intro t₀ m hm hno_nil
    cases hm with
    | @stepL _ _ s₁ _ _ htr hm_rest =>
      have hs₁_ne : s₁ ≠ [] := hno_nil [op] rest s₁ rfl (.stepL htr .refl)
      have hs₁_bot : ∃ tm : List V, s₁ = [v] ++ tm := by
        unfold stackSpec at htr
        rcases op with ⟨mth, arg, ret⟩
        cases mth <;> cases arg <;> cases ret <;> try exact False.elim htr
        · rename_i x
          exact ⟨t₀ ++ [x], by rw [htr, List.append_assoc]⟩
        · cases htr.1
        · rcases s₁ with _ | ⟨b, btl⟩
          · exact False.elim (hs₁_ne rfl)
          · simp only [List.cons_append, List.cons.injEq] at htr
            exact ⟨btl, by simp [htr.1]⟩
        · cases htr.1
        · exact ⟨t₀, htr.1⟩
      obtain ⟨tm, rfl⟩ := hs₁_bot
      refine ih hm_rest fun p₁ p₂ m' hps hm_p₁ ↦ ?_
      exact hno_nil (op :: p₁) p₂ m' (by simp [hps]) (.stepL htr hm_p₁)

/-- Completeness of `stackCNFGrammar Vals` on `S_ε` and `S_v`. -/
theorem stackCNFGrammar_derives_complete [DecidableEq V] {Vals : Finset V} :
    ∀ (n : ℕ),
      (∀ (w : List (StackAlpha V)), w.length = n → w ≠ [] →
        w ∈ wordsOver (stackAlphabet Vals) → (stackSpec V).lts.MTr [] w [] →
        (stackCNFGrammar Vals).toCFG.Derives [.nonterminal .eps] (w.map .terminal)) ∧
      (∀ (i : Fin Vals.card) (w : List (StackAlpha V)), w.length = n →
        w ∈ wordsOver (stackAlphabet Vals) →
        (stackSpec V).lts.MTr [stackNTVal Vals i] w [] →
        (∀ (p s : List (StackAlpha V)) (m : List V),
          w = p ++ s → s ≠ [] → (stackSpec V).lts.MTr [stackNTVal Vals i] p m → m ≠ []) →
        (stackCNFGrammar Vals).toCFG.Derives
          [.nonterminal (.track i)] (w.map .terminal)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hrule_der : ∀ {A B₁ B₂ : StackNT Vals} {u₁ u₂ : List (StackAlpha V)},
        .node A B₁ B₂ ∈ (stackCNFGrammar Vals).rules →
        (stackCNFGrammar Vals).toCFG.Derives [.nonterminal B₁] (u₁.map .terminal) →
        (stackCNFGrammar Vals).toCFG.Derives [.nonterminal B₂] (u₂.map .terminal) →
        (stackCNFGrammar Vals).toCFG.Derives [.nonterminal A] ((u₁ ++ u₂).map .terminal) := by
      intro A B₁ B₂ u₁ u₂ hr hd₁ hd₂
      rw [List.map_append]
      have hcfg : (Cslib.ChomskyNormalFormRule.node (T := StackAlpha V) A B₁ B₂).toContextFreeRule ∈
          (stackCNFGrammar Vals).toCFG.rules :=
        (stackCNFGrammar Vals).mem_toCFG_rules.mpr (Or.inl ⟨_, hr, rfl⟩)
      have hp : (stackCNFGrammar Vals).toCFG.Produces [.nonterminal A]
          [.nonterminal B₁, .nonterminal B₂] :=
        ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hcfg, rfl, rfl⟩
      exact hp.trans_derives (hd₁.append hd₂)
    have hleaf_der : ∀ {A : StackNT Vals} {a : StackAlpha V},
        .leaf A a ∈ (stackCNFGrammar Vals).rules →
        (stackCNFGrammar Vals).toCFG.Derives [.nonterminal A] ([a].map .terminal) := by
      intro A a hr
      exact ((stackCNFGrammar Vals).derives_iff_of_ne_nil (w := [a]) (by simp)).mpr
        (Or.inl ⟨a, rfl, hr⟩)
    constructor
    · -- Part 1: `S_ε` completeness.
      intro w hlen hw_ne hw_alpha hm
      cases w with
      | nil => exact False.elim (hw_ne rfl)
      | cons op₀ rest =>
        cases hm with
        | @stepL _ _ s₁ _ _ htr₀ hm_rest =>
          have hop₀_mem : op₀ ∈ stackAlphabet Vals :=
            (mem_wordsOver.mp hw_alpha) op₀ List.mem_cons_self
          obtain ⟨v, hv, hop₀_cases⟩ := mem_stackAlphabet.mp hop₀_mem
          obtain ⟨i, hi_val⟩ := exists_stackNTVal_eq hv
          subst hi_val
          have hop₀_push : op₀ = mkPush (stackNTVal Vals i) ∧ s₁ = [stackNTVal Vals i] := by
            rcases hop₀_cases with rfl | rfl | rfl
            · exact ⟨rfl, htr₀⟩
            · unfold stackSpec mkPop at htr₀
              have := congrArg List.length htr₀
              simp at this
            · unfold stackSpec mkPeek at htr₀
              rcases htr₀ with ⟨_, s'', hs''⟩
              have := congrArg List.length hs''
              simp at this
          rcases hop₀_push with ⟨rfl, rfl⟩
          obtain ⟨p₀, s₀, mid, hrest_split, hm_p₀, hmid_nil, hm_s₀, hmin_p₀⟩ :=
            stack_mtr_first_hit (· = []) hm_rest rfl
          subst hmid_nil
          have hrest_alpha : rest ∈ wordsOver (stackAlphabet Vals) :=
            mem_wordsOver.mpr fun a ha ↦ (mem_wordsOver.mp hw_alpha) a (List.mem_cons_of_mem _ ha)
          by_cases hs₀_nil : s₀ = []
          · subst hs₀_nil
            simp only [List.append_nil] at hrest_split
            rw [hrest_split] at hrest_alpha hlen
            have hder_push : (stackCNFGrammar Vals).toCFG.Derives
                [.nonterminal (.pushNT i)] ([mkPush (stackNTVal Vals i)].map .terminal) :=
              hleaf_der (mem_stackCNFGrammar_rules.mpr
                (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩))
            have hp₀_len : p₀.length < n := by simp at hlen; omega
            have hder_track := (ih p₀.length hp₀_len).2 i p₀ rfl hrest_alpha hm_p₀ hmin_p₀
            have hnode : .node .eps (.pushNT i) (.track i) ∈ (stackCNFGrammar Vals).rules :=
              mem_stackCNFGrammar_rules.mpr (Or.inr ⟨i, Or.inl rfl⟩)
            simpa [hrest_split] using hrule_der hnode hder_push hder_track
          · have hw₁_len : (mkPush (stackNTVal Vals i) :: p₀).length < n := by
              have := List.length_pos_iff_ne_nil.mpr hs₀_nil
              rw [hrest_split] at hlen
              simp only [List.length_cons, List.length_append] at hlen ⊢
              omega
            have hw₂_len : s₀.length < n := by
              rw [hrest_split] at hlen
              simp only [List.length_cons, List.length_append] at hlen
              omega
            have hw₁_alpha :
                (mkPush (stackNTVal Vals i) :: p₀) ∈ wordsOver (stackAlphabet Vals) := by
              rw [mem_wordsOver]
              intro a ha
              refine (mem_wordsOver.mp hw_alpha) a ?_
              rw [hrest_split]
              rcases List.mem_cons.mp ha with rfl | hap₀
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_append_left _ hap₀)
            have hw₂_alpha : s₀ ∈ wordsOver (stackAlphabet Vals) := by
              rw [mem_wordsOver]
              intro a ha
              refine (mem_wordsOver.mp hrest_alpha) a ?_
              rw [hrest_split]
              exact List.mem_append_right _ ha
            have hd₁ := (ih (mkPush (stackNTVal Vals i) :: p₀).length hw₁_len).1
              (mkPush (stackNTVal Vals i) :: p₀) rfl (by simp) hw₁_alpha (.stepL htr₀ hm_p₀)
            have hd₂ := (ih s₀.length hw₂_len).1 s₀ rfl hs₀_nil hw₂_alpha hm_s₀
            have hnode : .node .eps .eps .eps ∈ (stackCNFGrammar Vals).rules :=
              mem_stackCNFGrammar_rules.mpr (Or.inl rfl)
            simpa [hrest_split] using hrule_der hnode hd₁ hd₂
    · -- Part 2: `S_{v_i}` completeness.
      intro i w hlen hw_alpha hm hnever_nil
      let v := stackNTVal Vals i
      cases w with
      | nil =>
        have heq := Cslib.LTS.MTr.nil_eq (stackSpec V).lts hm
        simp at heq
      | cons op₁ tail =>
        cases hm with
        | @stepL _ _ s₁ _ _ htr₁ hm_tail =>
          have hop₁_mem : op₁ ∈ stackAlphabet Vals :=
            (mem_wordsOver.mp hw_alpha) op₁ List.mem_cons_self
          obtain ⟨u, hu, hop₁_cases⟩ := mem_stackAlphabet.mp hop₁_mem
          have htail_alpha : tail ∈ wordsOver (stackAlphabet Vals) :=
            mem_wordsOver.mpr fun a ha ↦ (mem_wordsOver.mp hw_alpha) a (List.mem_cons_of_mem _ ha)
          by_cases htail_nil : tail = []
          · subst htail_nil
            have hs₁_nil : s₁ = [] := Cslib.LTS.MTr.nil_eq (stackSpec V).lts hm_tail
            subst hs₁_nil
            rcases hop₁_cases with rfl | rfl | rfl
            · unfold stackSpec mkPush at htr₁
              simp at htr₁
            · unfold stackSpec mkPop at htr₁
              simp only [List.nil_append, List.cons.injEq, and_true] at htr₁
              have huv : u = stackNTVal Vals i := htr₁.symm
              rw [huv]
              exact hleaf_der (mem_stackCNFGrammar_rules.mpr
                (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))
            · unfold stackSpec mkPeek at htr₁
              simp at htr₁
          · have hs₁_ne : s₁ ≠ [] :=
              hnever_nil [op₁] tail s₁ rfl htail_nil (.stepL htr₁ .refl)
            rcases hop₁_cases with rfl | rfl | rfl
            · -- `op₁ = mkPush u`: `s₁ = [v] ++ [u]`.
              have hs₁_eq : s₁ = [v] ++ [u] := htr₁
              subst hs₁_eq
              obtain ⟨p₀, s₀, mid, htail_split, hm_p₀, hmid_le1, hm_s₀, hmin_p₀⟩ :=
                stack_mtr_first_hit (fun m ↦ m.length ≤ 1) hm_tail (by simp)
              have hp₀_ne : p₀ ≠ [] := by
                intro hp₀_nil
                subst hp₀_nil
                have heq := Cslib.LTS.MTr.nil_eq (stackSpec V).lts hm_p₀
                rw [← heq] at hmid_le1
                simp at hmid_le1
              have hmid_len1 : mid.length = 1 := by
                rcases p₀.eq_nil_or_concat with hnil | ⟨p_init, last_op, hconcat⟩
                · exact False.elim (hp₀_ne hnil)
                · rw [List.concat_eq_append] at hconcat
                  have hm_p₀' := hm_p₀
                  rw [hconcat] at hm_p₀'
                  obtain ⟨m_prev, hm_init, hm_last⟩ := hm_p₀'.split
                  have hprev_ge2 : 2 ≤ m_prev.length := by
                    have hnot := hmin_p₀ p_init [last_op] m_prev hconcat (by simp) hm_init
                    omega
                  cases hm_last with
                  | @stepL _ _ m_end _ _ htr_last hm_end_nil =>
                    have hend := Cslib.LTS.MTr.nil_eq (stackSpec V).lts hm_end_nil
                    subst hend
                    have hstep := (stack_tr_length_step htr_last).1
                    omega
              have hs₀_ne : s₀ ≠ [] := by
                intro hs₀_nil
                subst hs₀_nil
                have heq := Cslib.LTS.MTr.nil_eq (stackSpec V).lts hm_s₀
                rw [heq] at hmid_len1
                simp at hmid_len1
              have hmid_eq : mid = [v] := by
                obtain ⟨t₁, ht₁⟩ := stack_mtr_bottom_preserved v hm_p₀
                  (fun p₁ p₂ m' hps hm_p₁ ↦ by
                    by_cases hp₂ : p₂ = []
                    · subst hp₂
                      simp only [List.append_nil] at hps
                      subst hps
                      have heq := Cslib.LTS.Deterministic.eq_of_mTr hm_p₁ hm_p₀
                      rw [heq]
                      intro hnil
                      rw [hnil] at hmid_len1
                      simp at hmid_len1
                    · have hnot := hmin_p₀ p₁ p₂ m' hps hp₂ hm_p₁
                      intro hnil
                      apply hnot
                      simp [hnil])
                have hlen_t₁ := congrArg List.length ht₁
                rw [hmid_len1] at hlen_t₁
                simp only [List.singleton_append, List.length_cons] at hlen_t₁
                have ht₁_len0 : t₁.length = 0 := by omega
                have ht₁_nil := List.eq_nil_of_length_eq_zero ht₁_len0
                subst ht₁_nil
                exact ht₁
              have hm_p₀_v : (stackSpec V).lts.MTr ([v] ++ [u]) p₀ ([v] ++ []) := by
                simpa [hmid_eq] using hm_p₀
              have hm_p₀_strip : (stackSpec V).lts.MTr [u] p₀ [] :=
                stack_mtr_strip_bottom_nonempty v hm_p₀_v fun p₁ p₂ m hps hp₂ hm_p₁ ↦ by
                  have hnot := hmin_p₀ p₁ p₂ m hps hp₂ hm_p₁
                  omega
              have hm_eps : (stackSpec V).lts.MTr [] (mkPush u :: p₀) [] :=
                .stepL rfl hm_p₀_strip
              have hw₁_len : (mkPush u :: p₀).length < n := by
                have := List.length_pos_iff_ne_nil.mpr hs₀_ne
                rw [htail_split] at hlen
                simp only [List.length_cons, List.length_append] at hlen ⊢
                omega
              have hw₂_len : s₀.length < n := by
                rw [htail_split] at hlen
                simp only [List.length_cons, List.length_append] at hlen
                omega
              have hw₁_alpha : (mkPush u :: p₀) ∈ wordsOver (stackAlphabet Vals) := by
                rw [mem_wordsOver]
                intro a ha
                rcases List.mem_cons.mp ha with rfl | hap₀
                · exact hop₁_mem
                · refine (mem_wordsOver.mp htail_alpha) a ?_
                  rw [htail_split]
                  exact List.mem_append_left _ hap₀
              have hw₂_alpha : s₀ ∈ wordsOver (stackAlphabet Vals) := by
                rw [mem_wordsOver]
                intro a ha
                refine (mem_wordsOver.mp htail_alpha) a ?_
                rw [htail_split]
                exact List.mem_append_right _ ha
              have hd₁ := (ih (mkPush u :: p₀).length hw₁_len).1 (mkPush u :: p₀) rfl (by simp)
                hw₁_alpha hm_eps
              rw [hmid_eq] at hm_s₀ hm_p₀
              have hd₂ := (ih s₀.length hw₂_len).2 i s₀ rfl hw₂_alpha hm_s₀
                (fun q r m' hs₀_qr hr_ne hm_q ↦ by
                  have h1 : (stackSpec V).lts.MTr [v] (mkPush u :: p₀) [v] :=
                    .stepL htr₁ hm_p₀
                  have hprefix_mtr := h1.comp (stackSpec V).lts hm_q
                  exact hnever_nil ((mkPush u :: p₀) ++ q) r m'
                    (by simp [htail_split, hs₀_qr, List.append_assoc]) hr_ne hprefix_mtr)
              have hnode : .node (.track i) .eps (.track i) ∈ (stackCNFGrammar Vals).rules :=
                mem_stackCNFGrammar_rules.mpr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)
              simpa [htail_split] using hrule_der hnode hd₁ hd₂
            · -- `op₁ = mkPop u`: contradicts `hs₁_ne`.
              unfold stackSpec mkPop at htr₁
              have hlen_eq := congrArg List.length htr₁
              simp only [List.length_singleton, List.length_append] at hlen_eq
              have hs₁_len0 : s₁.length = 0 := by omega
              exact False.elim (hs₁_ne (List.eq_nil_of_length_eq_zero hs₁_len0))
            · -- `op₁ = mkPeek u`: `u = v` and `s₁ = [v]`.
              have huv : u = v ∧ s₁ = [v] := by
                unfold stackSpec mkPeek at htr₁
                rcases htr₁ with ⟨hs₁_v, s'', hs''⟩
                have hlen_s'' := congrArg List.length hs''
                simp only [List.length_singleton, List.length_append] at hlen_s''
                have hs''_len0 : s''.length = 0 := by omega
                have hs''_nil := List.eq_nil_of_length_eq_zero hs''_len0
                subst hs''_nil
                simp only [List.nil_append, List.cons.injEq, and_true] at hs''
                exact ⟨hs''.symm, hs₁_v⟩
              rcases huv with ⟨huv_eq, hs₁_v⟩
              rw [hs₁_v] at hm_tail
              have htr₁' : (stackSpec V).lts.Tr [v] (mkPeek v) [v] := ⟨rfl, [], rfl⟩
              have htail_len : tail.length < n := by simp at hlen; omega
              have hd_peek : (stackCNFGrammar Vals).toCFG.Derives
                  [.nonterminal (.peekNT i)] ([mkPeek v].map .terminal) :=
                hleaf_der (mem_stackCNFGrammar_rules.mpr
                  (Or.inr ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩))
              have hd_tail := (ih tail.length htail_len).2 i tail rfl htail_alpha hm_tail
                (fun q r m' htail_qr hr_ne hm_q ↦
                  hnever_nil (mkPeek v :: q) r m'
                    (by simp [huv_eq, htail_qr]) hr_ne (.stepL htr₁' hm_q))
              have hnode : .node (.track i) (.peekNT i) (.track i) ∈
                  (stackCNFGrammar Vals).rules :=
                mem_stackCNFGrammar_rules.mpr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)
              simpa [huv_eq] using hrule_der hnode hd_peek hd_tail

/-- **Proposition 5.3 (Exact language of `stackCNFGrammar Vals`)** (`stack.tex:176-182`): for any
finite value set `Vals`, `(stackCNFGrammar Vals).toCFG.language` equals
`reducedStackSpec V ⊓ wordsOver (stackAlphabet Vals)`. -/
theorem prop_5_3_stack_cfg_language [DecidableEq V] (Vals : Finset V) :
    (stackCNFGrammar Vals).toCFG.language =
      reducedStackSpec V ⊓ wordsOver (stackAlphabet Vals) := by
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  change (stackCNFGrammar Vals).toCFG.Derives [.nonterminal .eps] (w.map .terminal) ↔
    w ∈ reducedStackSpec V ∧ w ∈ wordsOver (stackAlphabet Vals)
  constructor
  · intro hder
    obtain ⟨hw_alpha, hw_ne, hbase⟩ := stackCNFGrammar_derives_sound w.length .eps w rfl hder
    refine ⟨⟨hw_ne, hbase [], fun op hop ↦ ?_⟩, hw_alpha⟩
    obtain ⟨v, _, hcases⟩ := mem_stackAlphabet.mp ((mem_wordsOver.mp hw_alpha) op hop)
    rcases hcases with rfl | rfl | rfl <;> simp [mkPush, mkPop, mkPeek]
  · rintro ⟨⟨hw_ne, hm, _⟩, hw_alpha⟩
    exact (stackCNFGrammar_derives_complete w.length).1 w rfl hw_ne hw_alpha hm

/-- Public witness for the alphabet distinction in **Proposition 5.3** (`stack.tex:178`): for the
well-formed 2-process stack history `H = {push(0)_ok, pop()_0}` with positive non-tied timestamps,
`stackCNFGrammar (stackHistoryValues H)` generates `[push(0)_ok, peek()_0, pop()_0]`, which lies in
`reducedStackSpec ℕ ⊓ wordsOver (stackAlphabet (stackHistoryValues H))` but not in
`reducedStackSpec ℕ ⊓ wordsOver H.alpha` because `peek()_0 ∉ H.alpha`. -/
theorem stack_cfg_language_ne_inter_gamma_star :
    ∃ H : History ℕ (Fin 2) StackMethod (Option ℕ) (StackRet ℕ),
      H.WellFormed ∧ H.HasPositiveTimes ∧ H.NoEndpointTie ∧
      (stackCNFGrammar (stackHistoryValues H)).toCFG.language ≠
        reducedStackSpec ℕ ⊓ wordsOver H.alpha := by
  let o₁ : Operation ℕ (Fin 2) StackMethod (Option ℕ) (StackRet ℕ) :=
    ⟨0, 0, .push, some 0, .ok, 1, 2, by norm_num⟩
  let o₂ : Operation ℕ (Fin 2) StackMethod (Option ℕ) (StackRet ℕ) :=
    ⟨1, 1, .pop, none, .val 0, 3, 4, by norm_num⟩
  let H : History ℕ (Fin 2) StackMethod (Option ℕ) (StackRet ℕ) := {o₁, o₂}
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a ha b hb hid ↦ ?_, fun a ha b hb hne hproc ↦ ?_⟩
    · simp only [H, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [o₁, o₂]
    · simp only [H, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hne rfl)
      · exact False.elim (Fin.zero_ne_one hproc)
      · exact False.elim (Fin.zero_ne_one.symm hproc)
      · exact False.elim (hne rfl)
  · intro o ho
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl <;> norm_num [o₁, o₂]
  · intro a ha b hb
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [o₁, o₂]
  · intro heq
    let w : List (StackAlpha ℕ) := [mkPush 0, mkPeek 0, mkPop 0]
    have hw_red : w ∈ reducedStackSpec ℕ := by
      refine ⟨by simp [w], ?_, ?_⟩
      · exact .stepL rfl (.stepL ⟨rfl, [], rfl⟩ (.stepL rfl .refl))
      · intro op hop
        simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hop
        rcases hop with rfl | rfl | rfl <;> simp [mkPush, mkPeek, mkPop]
    have h0_vals : (0 : ℕ) ∈ stackHistoryValues H := by
      have ho₁H : o₁ ∈ H := by simp [H]
      exact Finset.mem_biUnion.mpr ⟨o₁, ho₁H, by simp [o₁]⟩
    have hw_alpha : w ∈ wordsOver (stackAlphabet (stackHistoryValues H)) := by
      rw [mem_wordsOver]
      intro op hop
      simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl | rfl
      · exact mem_stackAlphabet.mpr ⟨0, h0_vals, Or.inl rfl⟩
      · exact mem_stackAlphabet.mpr ⟨0, h0_vals, Or.inr (Or.inr rfl)⟩
      · exact mem_stackAlphabet.mpr ⟨0, h0_vals, Or.inr (Or.inl rfl)⟩
    have hw_in : w ∈ (stackCNFGrammar (stackHistoryValues H)).toCFG.language := by
      rw [prop_5_3_stack_cfg_language]
      exact ⟨hw_red, hw_alpha⟩
    rw [heq] at hw_in
    have hpeek_in : mkPeek 0 ∈ H.alpha :=
      (mem_wordsOver.mp hw_in.2) (mkPeek 0) (by simp [w])
    obtain ⟨o, hoH, hohar⟩ := Finset.mem_image.mp hpeek_in
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hoH
    rcases hoH with rfl | rfl
    · have := congrArg AbstractOp.method hohar
      simp [o₁] at this
    · have := congrArg AbstractOp.method hohar
      simp [o₂] at this

/-- **Proposition 5.3 (Intersection with `wordsOver H.alpha`)** (`stack.tex:176-182`): for any stack
history `H`, intersecting `(stackCNFGrammar (stackHistoryValues H)).toCFG.language` with `Γ_H*`
yields `reducedStackSpec V ⊓ wordsOver H.alpha` unconditionally. -/
theorem prop_5_3_stack_cfg_inter_gamma {Id P : Type*} [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) :
    (stackCNFGrammar (stackHistoryValues H)).toCFG.language ⊓ wordsOver H.alpha =
      reducedStackSpec V ⊓ wordsOver H.alpha := by
  rw [prop_5_3_stack_cfg_language]
  ext w
  change (w ∈ reducedStackSpec V ∧ w ∈ wordsOver (stackAlphabet (stackHistoryValues H))) ∧
      w ∈ wordsOver H.alpha ↔
    w ∈ reducedStackSpec V ∧ w ∈ wordsOver H.alpha
  constructor
  · exact fun h ↦ ⟨h.1.1, h.2⟩
  · rintro ⟨hw_red, hw_gamma⟩
    refine ⟨⟨hw_red, ?_⟩, hw_gamma⟩
    rw [mem_wordsOver]
    have htr_mem : ∀ {s₁ s₂ : List V} {u : List (StackAlpha V)},
        (stackSpec V).lts.MTr s₁ u s₂ → ∀ op ∈ u, ∃ u₁ u₂, (stackSpec V).lts.Tr u₁ op u₂ := by
      intro s₁ s₂ u hm
      induction hm with
      | refl => intro op hop; simp at hop
      | @stepL a b c rest d htr _ ih =>
        intro op hop
        rcases List.mem_cons.mp hop with rfl | hrest
        · exact ⟨a, c, htr⟩
        · exact ih op hrest
    intro op hop
    obtain ⟨u₁, u₂, htr⟩ := htr_mem hw_red.2.1 op hop
    have hno_fail : op.ret ≠ .fail := hw_red.2.2 op hop
    obtain ⟨o, hoH, ho_abs⟩ := Finset.mem_image.mp ((mem_wordsOver.mp hw_gamma) op hop)
    unfold stackSpec at htr
    rcases op with ⟨mth, arg, ret⟩
    cases mth <;> cases arg <;> cases ret <;> try exact False.elim htr
    · rename_i v
      refine mem_stackAlphabet.mpr ⟨v, ?_, Or.inl rfl⟩
      have ho_arg : o.arg = some v := congrArg AbstractOp.arg ho_abs
      exact Finset.mem_biUnion.mpr ⟨o, hoH, Finset.mem_union_left _ (by simp [ho_arg])⟩
    · exact False.elim (hno_fail rfl)
    · rename_i v
      refine mem_stackAlphabet.mpr ⟨v, ?_, Or.inr (Or.inl rfl)⟩
      have ho_ret : o.ret = .val v := congrArg AbstractOp.ret ho_abs
      exact Finset.mem_biUnion.mpr ⟨o, hoH, Finset.mem_union_right _ (by simp [ho_ret])⟩
    · exact False.elim (hno_fail rfl)
    · rename_i v
      refine mem_stackAlphabet.mpr ⟨v, ?_, Or.inr (Or.inr rfl)⟩
      have ho_ret : o.ret = .val v := congrArg AbstractOp.ret ho_abs
      exact Finset.mem_biUnion.mpr ⟨o, hoH, Finset.mem_union_right _ (by simp [ho_ret])⟩

/-- **Proposition 5.3 (Frontier-graph reachability equivalence)** (`stack.tex:176-187`): Algorithm 2
instantiated with `stackCNFGrammar (stackHistoryValues H)` decides `reducedStackSpec V`-reachability
on `frontierGraph H` without filtering leaf rules. -/
theorem prop_5_3_frontierGraph_reach_iff {Id P : Type*} [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) :
    stackLin (stackCNFGrammar (stackHistoryValues H)) H = true ↔
      LanguageReachable (frontierGraph H) (reducedStackSpec V) ∅ H :=
  stackLin_eq_true_iff_languageReachable (reducedStackSpec V)
    (stackCNFGrammar (stackHistoryValues H)) H (prop_5_3_stack_cfg_inter_gamma H)

/-- Values mentioned in a finite subset `Γ ⊆ StackAlpha V`. -/
def stackAlphaValues [DecidableEq V] (Γ : Finset (StackAlpha V)) : Finset V :=
  Γ.biUnion fun op ↦
    (match op.arg with | some v => {v} | none => ∅) ∪
    (match op.ret with | .val v => {v} | _ => ∅)

/-- Sub-alphabet-filtered CNF grammar whose leaf rules are restricted to `Γ`, recognizing
`reducedStackSpec V ⊓ wordsOver Γ` literally (`stack.tex:178`). -/
@[expose]
noncomputable def stackCNFGrammarFiltered [DecidableEq V] (Γ : Finset (StackAlpha V)) :
    Cslib.ChomskyNormalFormGrammar (StackAlpha V) where
  NT := StackNT (stackAlphaValues Γ)
  initial := .eps
  rules := (stackCNFGrammar (stackAlphaValues Γ)).rules.filter fun r ↦
    match r with
    | .node _ _ _ => true
    | .leaf _ a => decide (a ∈ Γ)
  nilRule := false
  initial_notMem_output := by simp

/-- `stackCNFGrammarFiltered Γ` recognizes `reducedStackSpec V ⊓ wordsOver Γ` with exact
equality. -/
theorem stackCNFGrammarFiltered_language [DecidableEq V] (Γ : Finset (StackAlpha V)) :
    (stackCNFGrammarFiltered Γ).toCFG.language = reducedStackSpec V ⊓ wordsOver Γ := by
  let Vals := stackAlphaValues Γ
  have hsub_sound : ∀ (n : ℕ) (nt : StackNT Vals) (w : List (StackAlpha V)),
      w.length = n →
      (stackCNFGrammarFiltered Γ).toCFG.Derives [.nonterminal nt] (w.map .terminal) →
      (stackCNFGrammar Vals).toCFG.Derives [.nonterminal nt] (w.map .terminal) ∧
        w ∈ wordsOver Γ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro nt w hlen hder
      have hne : w ≠ [] := by
        intro hnil; subst hnil
        have := ((stackCNFGrammarFiltered Γ).derives_nil_iff (A := nt)).mp hder
        simp [stackCNFGrammarFiltered] at this
      rcases ((stackCNFGrammarFiltered Γ).derives_iff_of_ne_nil hne).mp hder with
        ⟨a, rfl, hleaf⟩ | ⟨B₁, B₂, w₁, w₂, hnode, hw₁, hw₂, rfl, hd₁, hd₂⟩
      · have hfilt := List.mem_filter.mp hleaf
        have haΓ : a ∈ Γ := of_decide_eq_true hfilt.2
        refine ⟨((stackCNFGrammar Vals).derives_iff_of_ne_nil (by simp)).mpr
          (Or.inl ⟨a, rfl, hfilt.1⟩), ?_⟩
        rw [mem_wordsOver]; intro x hx; simp only [List.mem_singleton] at hx; rwa [hx]
      · have hnode₀ := (List.mem_filter.mp hnode).1
        have hlen₁ : w₁.length < n := by
          have := List.length_pos_iff_ne_nil.mpr hw₂; simp at hlen; omega
        have hlen₂ : w₂.length < n := by
          have := List.length_pos_iff_ne_nil.mpr hw₁; simp at hlen; omega
        obtain ⟨hd₁₀, hw₁Γ⟩ := ih w₁.length hlen₁ B₁ w₁ rfl hd₁
        obtain ⟨hd₂₀, hw₂Γ⟩ := ih w₂.length hlen₂ B₂ w₂ rfl hd₂
        have hr₀ :
            (Cslib.ChomskyNormalFormRule.node (T := StackAlpha V) nt B₁ B₂).toContextFreeRule
            ∈ (stackCNFGrammar Vals).toCFG.rules :=
          (stackCNFGrammar Vals).mem_toCFG_rules.mpr (Or.inl ⟨_, hnode₀, rfl⟩)
        have hp₀ := ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr₀, rfl, rfl⟩
        refine ⟨by rw [List.map_append]; exact hp₀.trans_derives (hd₁₀.append hd₂₀), ?_⟩
        rw [mem_wordsOver] at hw₁Γ hw₂Γ ⊢
        intro x hx
        rcases List.mem_append.mp hx with hx₁ | hx₂
        · exact hw₁Γ x hx₁
        · exact hw₂Γ x hx₂
  have hlift_der : ∀ (n : ℕ) (nt : StackNT Vals) (w : List (StackAlpha V)),
      w.length = n → w ∈ wordsOver Γ →
      (stackCNFGrammar Vals).toCFG.Derives [.nonterminal nt] (w.map .terminal) →
      (stackCNFGrammarFiltered Γ).toCFG.Derives [.nonterminal nt] (w.map .terminal) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro nt w hlen hwΓ hder
      have hne : w ≠ [] := by
        intro hnil; subst hnil
        have := ((stackCNFGrammar Vals).derives_nil_iff (A := nt)).mp hder
        simp [stackCNFGrammar] at this
      rcases ((stackCNFGrammar Vals).derives_iff_of_ne_nil hne).mp hder with
        ⟨a, rfl, hleaf⟩ | ⟨B₁, B₂, w₁, w₂, hnode, hw₁, hw₂, rfl, hd₁, hd₂⟩
      · have haΓ : a ∈ Γ := (mem_wordsOver.mp hwΓ) a List.mem_cons_self
        have hleaf' : .leaf nt a ∈ (stackCNFGrammarFiltered Γ).rules :=
          List.mem_filter.mpr ⟨hleaf, decide_eq_true haΓ⟩
        exact ((stackCNFGrammarFiltered Γ).derives_iff_of_ne_nil (by simp)).mpr
          (Or.inl ⟨a, rfl, hleaf'⟩)
      · have hnode' : .node nt B₁ B₂ ∈ (stackCNFGrammarFiltered Γ).rules :=
          List.mem_filter.mpr ⟨hnode, rfl⟩
        have hlen₁ : w₁.length < n := by
          have := List.length_pos_iff_ne_nil.mpr hw₂; simp at hlen; omega
        have hlen₂ : w₂.length < n := by
          have := List.length_pos_iff_ne_nil.mpr hw₁; simp at hlen; omega
        have hw₁Γ : w₁ ∈ wordsOver Γ :=
          mem_wordsOver.mpr fun x hx ↦ (mem_wordsOver.mp hwΓ) x (List.mem_append_left _ hx)
        have hw₂Γ : w₂ ∈ wordsOver Γ :=
          mem_wordsOver.mpr fun x hx ↦ (mem_wordsOver.mp hwΓ) x (List.mem_append_right _ hx)
        have hd₁' := ih w₁.length hlen₁ B₁ w₁ rfl hw₁Γ hd₁
        have hd₂' := ih w₂.length hlen₂ B₂ w₂ rfl hw₂Γ hd₂
        have hr' :
            (Cslib.ChomskyNormalFormRule.node (T := StackAlpha V) nt B₁ B₂).toContextFreeRule
            ∈ (stackCNFGrammarFiltered Γ).toCFG.rules :=
          (stackCNFGrammarFiltered Γ).mem_toCFG_rules.mpr (Or.inl ⟨_, hnode', rfl⟩)
        have hp' := ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr', rfl, rfl⟩
        rw [List.map_append]
        exact hp'.trans_derives (hd₁'.append hd₂')
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  change (stackCNFGrammarFiltered Γ).toCFG.Derives [.nonterminal .eps] (w.map .terminal)
    ↔ w ∈ reducedStackSpec V ∧ w ∈ wordsOver Γ
  constructor
  · intro hder
    obtain ⟨hder₀, hwΓ⟩ := hsub_sound w.length .eps w rfl hder
    have hmem₀ : w ∈ (stackCNFGrammar Vals).toCFG.language := by
      rw [ContextFreeGrammar.mem_language_iff]
      exact hder₀
    rw [prop_5_3_stack_cfg_language] at hmem₀
    exact ⟨hmem₀.1, hwΓ⟩
  · rintro ⟨hw_red, hwΓ⟩
    have hw_alpha : w ∈ wordsOver (stackAlphabet Vals) := by
      rw [mem_wordsOver]
      have htr_mem : ∀ {s₁ s₂ : List V} {u : List (StackAlpha V)},
          (stackSpec V).lts.MTr s₁ u s₂ → ∀ op ∈ u, ∃ u₁ u₂, (stackSpec V).lts.Tr u₁ op u₂ := by
        intro s₁ s₂ u hm
        induction hm with
        | refl => intro op hop; simp at hop
        | @stepL a b c rest d htr _ ih =>
          intro op hop
          rcases List.mem_cons.mp hop with rfl | hrest
          · exact ⟨a, c, htr⟩
          · exact ih op hrest
      intro op hop
      obtain ⟨u₁, u₂, htr⟩ := htr_mem hw_red.2.1 op hop
      have hno_fail : op.ret ≠ .fail := hw_red.2.2 op hop
      have hopΓ : op ∈ Γ := (mem_wordsOver.mp hwΓ) op hop
      unfold stackSpec at htr
      rcases op with ⟨mth, arg, ret⟩
      cases mth <;> cases arg <;> cases ret <;> try exact False.elim htr
      · rename_i v
        exact mem_stackAlphabet.mpr ⟨v,
          Finset.mem_biUnion.mpr ⟨_, hopΓ, Finset.mem_union_left _ (by simp)⟩, Or.inl rfl⟩
      · exact False.elim (hno_fail rfl)
      · rename_i v
        exact mem_stackAlphabet.mpr ⟨v,
          Finset.mem_biUnion.mpr ⟨_, hopΓ, Finset.mem_union_right _ (by simp)⟩, Or.inr (Or.inl rfl)⟩
      · exact False.elim (hno_fail rfl)
      · rename_i v
        exact mem_stackAlphabet.mpr ⟨v,
          Finset.mem_biUnion.mpr ⟨_, hopΓ, Finset.mem_union_right _ (by simp)⟩, Or.inr (Or.inr rfl)⟩
    have hmem₀ : w ∈ (stackCNFGrammar Vals).toCFG.language := by
      rw [prop_5_3_stack_cfg_language]
      exact ⟨hw_red, hw_alpha⟩
    rw [ContextFreeGrammar.mem_language_iff] at hmem₀
    exact hlift_der w.length .eps w rfl hwΓ hmem₀

/-- `reducedStackSpec V` satisfies the CFDT finite-projection condition for every finite subset
`Γ ⊆ StackAlpha V`. -/
theorem isContextFree_reducedStackSpec_inter (Γ : Finset (StackAlpha V)) :
    (reducedStackSpec V ⊓ wordsOver Γ).IsContextFree := by
  classical
  exact ⟨(stackCNFGrammarFiltered Γ).toCFG, stackCNFGrammarFiltered_language Γ⟩

end StackCNFGrammar

end Papers.arxiv_2509_05586
