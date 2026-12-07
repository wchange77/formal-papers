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

public import Papers.arxiv_2509_05586.StackReductions

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubic & Sub-Cubic Stack Reachability and Theorem 5.7 (Section 5.2 & Appendices A–B)

Formalization of the fine-grained cubic and sub-cubic `Stack` reachability algorithms, Appendices A
and B, and Theorem 5.7 of *Fixed Parameter Tractable Linearizability Monitoring*
(`arXiv:2509.05586`, `stack.tex:211-262, 312-319`, `app/app_stack.tex`,
`app/app_stack_subcubic.tex`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Functionality (`|M(I₁, I₂)| ≤ 1`), Lemma 5.3 (`O(|N_H|^3)`), and Lemma B.1**:
   `stackCNFGrammar_functional_perm`, `card_stack_cykTable_le_one`, `fastStackReach`,
   `lem_5_3_stack_cubic_reachability`, and `lem_B_1_tran_clo_card`.
2. **Transitive-Closure Reduction (Lemma A.1) and Boolean Matrix Multiplication Reduction
   (Lemma A.3 / B.2)**:
   `cnfMatPow`, `cnfTransClo`, `lem_A_1_lt_reduce`, `boolMatMul`, `encodeStackLeft`,
   `encodeStackRight`, `decodeStackBMM`, and `lem_A_3_mm_bmm_reduce` (exact simulation on
   `(2kN + 2N) × (2kN + 2N)` boolean matrices with `O(kN^2)` decoding).
3. **Valiant's Non-Associative Divide-and-Conquer Transitive Closure (Lemmas A.2, A.4, 5.4) and
   Theorem 5.7**:
   `valiantComplete`, `valiantTransClo`, `valiantTransClo_eq_cykDagTable`, boundary witnesses
   `not_asymp_pow_mul_log_le_pow` (`app_stack_subcubic.tex:75-76`) and
   `not_asymp_k_pow_omega_le_k` (`stack.tex:251`), `lem_A_2_t_mm_reduce`,
   `lem_5_4_stack_subcubic_reachability`, `fullStackMonitor`, `thm_5_7_stack_fpt`, and
   2-process concurrent witness `nonvacuous_stack_fpt_witness`.
-/

public section

namespace Papers.arxiv_2509_05586

open PaperLib
open PaperLib.IntervalOrder
open PaperLib.FormalLanguage

section FunctionalityAndLemma53AndB1

variable {Id P V : Type*}

/-- Net `push(x) - pop(x)` balance of a single stack abstract operation. -/
def opPushDelta [DecidableEq V] (x : V) (op : StackAlpha V) : ℤ :=
  match op.method, op.arg, op.ret with
  | .push, some y, .ok => if y = x then 1 else 0
  | .pop, none, .val y => if y = x then -1 else 0
  | _, _, _ => 0

/-- Net `push(x) - pop(x)` balance along a word `w` (`stack.tex:223-225`). -/
def netPushCount [DecidableEq V] (x : V) (w : List (StackAlpha V)) : ℤ :=
  (w.map (opPushDelta x)).sum

/-- `netPushCount x` is invariant under list permutations. -/
theorem netPushCount_perm [DecidableEq V] (x : V) {w₁ w₂ : List (StackAlpha V)}
    (hp : w₁.Perm w₂) : netPushCount x w₁ = netPushCount x w₂ :=
  (hp.map (opPushDelta x)).sum_eq

/-- Along any `(stackSpec V)` multi-step run `s₁ →^w s₂`, `netPushCount x w` equals the change in
occurrences of `x` on the stack. -/
theorem stack_mtr_netPushCount [DecidableEq V] (x : V) :
    ∀ {s₁ s₂ : List V} {w : List (StackAlpha V)},
      (stackSpec V).lts.MTr s₁ w s₂ →
      netPushCount x w = (s₂.count x : ℤ) - (s₁.count x : ℤ) := by
  intro s₁ s₂ w hm
  induction hm with
  | refl => simp [netPushCount]
  | @stepL u op v rest s_end htr _ ih =>
    have hstep : opPushDelta x op = (v.count x : ℤ) - (u.count x : ℤ) := by
      rw [stackSpec_tr_iff] at htr
      rcases op with ⟨mth, arg, ret⟩
      cases mth <;> cases arg <;> cases ret <;> try exact False.elim htr
      · rename_i y
        rw [htr, List.count_append, List.count_singleton]
        dsimp only [opPushDelta]; by_cases hy : y = x <;> simp [hy]
      · simp [opPushDelta, htr.1, htr.2]
      · rename_i y
        rw [htr, List.count_append, List.count_singleton]
        dsimp only [opPushDelta]; by_cases hy : y = x <;> simp [hy]
      · simp [opPushDelta, htr.1, htr.2]
      · simp [opPushDelta, htr.1]
    simp only [netPushCount, List.map_cons, List.sum_cons] at ih ⊢
    linarith

/-- **Functionality of `stackCNFGrammar Vals` across permutations** (`stack.tex:220-225`): if two
permuted words `w₁.Perm w₂` are derived from `A₁` and `A₂` respectively in `stackCNFGrammar Vals`,
then `A₁ = A₂`. -/
theorem stackCNFGrammar_functional_perm {Vals : Finset V}
    {w₁ w₂ : List (StackAlpha V)} {A₁ A₂ : StackNT Vals}
    (hperm : w₁.Perm w₂)
    (hd₁ : (stackCNFGrammar Vals).toCFG.Derives [.nonterminal A₁] (w₁.map .terminal))
    (hd₂ : (stackCNFGrammar Vals).toCFG.Derives [.nonterminal A₂] (w₂.map .terminal)) :
    A₁ = A₂ := by
  classical
  obtain ⟨halpha₁, hsem₁⟩ := stackCNFGrammar_derives_sound w₁.length A₁ w₁ rfl hd₁
  obtain ⟨halpha₂, hsem₂⟩ := stackCNFGrammar_derives_sound w₂.length A₂ w₂ rfl hd₂
  have hlen_eq : w₁.length = w₂.length := hperm.length_eq
  have heps_len : ∀ {u : List (StackAlpha V)}, u ≠ [] →
      u ∈ wordsOver (stackAlphabet Vals) → (stackSpec V).lts.MTr [] u [] → 2 ≤ u.length := by
    intro u hne halpha hm
    rcases u with _ | ⟨op, _ | ⟨op₂, tl⟩⟩
    · exact False.elim (hne rfl)
    · exfalso
      cases hm with
      | @stepL _ _ s₁ _ _ htr hm_nil =>
        have hs₁ : s₁ = [] := Cslib.LTS.MTr.nil_eq (stackSpec V).lts hm_nil
        subst hs₁
        obtain ⟨x, _, rfl | rfl | rfl⟩ :=
            mem_stackAlphabet.mp ((mem_wordsOver.mp halpha) op (by simp)) <;>
          simp at htr
    · simp
  cases A₁ <;> cases A₂ <;> dsimp only at hsem₁ hsem₂ <;>
    (try rw [trackSemantics_iff] at hsem₁) <;> (try rw [trackSemantics_iff] at hsem₂)
  · rfl
  · rename_i i₂
    have hc₁ := stack_mtr_netPushCount (stackNTVal Vals i₂) (hsem₁.2 [])
    have hc₂ := stack_mtr_netPushCount (stackNTVal Vals i₂) (hsem₂.2.2.1 [])
    have hp := netPushCount_perm (stackNTVal Vals i₂) hperm
    simp at hc₁ hc₂; linarith
  · rename_i i₂; subst hsem₂
    have hc₁ := stack_mtr_netPushCount (stackNTVal Vals i₂) (hsem₁.2 [])
    have hp := netPushCount_perm (stackNTVal Vals i₂) hperm
    simp [netPushCount, opPushDelta] at hc₁ hp; linarith
  · rename_i i₂; subst hsem₂
    have hge2 := heps_len hsem₁.1 halpha₁ (hsem₁.2 [])
    rw [hlen_eq] at hge2; simp at hge2
  · rename_i i₁
    have hc₁ := stack_mtr_netPushCount (stackNTVal Vals i₁) (hsem₁.2.2.1 [])
    have hc₂ := stack_mtr_netPushCount (stackNTVal Vals i₁) (hsem₂.2 [])
    have hp := netPushCount_perm (stackNTVal Vals i₁) hperm
    simp at hc₁ hc₂; linarith
  · rename_i i₁ i₂
    by_cases hii : i₁ = i₂
    · exact congrArg StackNTIdx.track hii
    · exfalso
      have hvv : stackNTVal Vals i₁ ≠ stackNTVal Vals i₂ :=
        fun h ↦ hii (stackNTVal_injective Vals h)
      have hc₁ := stack_mtr_netPushCount (stackNTVal Vals i₁) (hsem₁.2.2.1 [])
      have hc₂ := stack_mtr_netPushCount (stackNTVal Vals i₁) (hsem₂.2.2.1 [])
      have hp := netPushCount_perm (stackNTVal Vals i₁) hperm
      simp [Ne.symm hvv] at hc₁ hc₂; linarith
  · rename_i i₁ i₂; subst hsem₂
    have hc₁ := stack_mtr_netPushCount (stackNTVal Vals i₁) (hsem₁.2.2.1 [])
    have hp := netPushCount_perm (stackNTVal Vals i₁) hperm
    by_cases hvv : stackNTVal Vals i₂ = stackNTVal Vals i₁ <;>
      simp [netPushCount, opPushDelta, hvv] at hc₁ hp <;> linarith
  · rename_i i₁ i₂; subst hsem₂
    have hc₁ := stack_mtr_netPushCount (stackNTVal Vals i₁) (hsem₁.2.2.1 [])
    have hp := netPushCount_perm (stackNTVal Vals i₁) hperm
    simp [netPushCount, opPushDelta] at hc₁ hp; linarith
  · rename_i i₁; subst hsem₁
    have hc₂ := stack_mtr_netPushCount (stackNTVal Vals i₁) (hsem₂.2 [])
    have hp := netPushCount_perm (stackNTVal Vals i₁) hperm
    simp [netPushCount, opPushDelta] at hc₂ hp; linarith
  · rename_i i₁ i₂; subst hsem₁
    have hc₂ := stack_mtr_netPushCount (stackNTVal Vals i₁) (hsem₂.2.2.1 [])
    have hp := netPushCount_perm (stackNTVal Vals i₁) hperm
    by_cases hvv : stackNTVal Vals i₁ = stackNTVal Vals i₂ <;>
      simp [netPushCount, opPushDelta, hvv] at hc₂ hp <;> linarith
  · rename_i i₁ i₂; subst hsem₁ hsem₂
    have heq := List.singleton_inj.mp (List.perm_singleton.mp hperm)
    simp only [mkPush_inj] at heq
    exact congrArg StackNTIdx.pushNT (stackNTVal_injective Vals heq)
  · rename_i i₁ i₂; subst hsem₁ hsem₂
    exact absurd (List.singleton_inj.mp (List.perm_singleton.mp hperm)) (mkPush_ne_mkPeek _ _)
  · rename_i i₁; subst hsem₁
    have hge2 := heps_len hsem₂.1 halpha₂ (hsem₂.2 [])
    rw [← hlen_eq] at hge2; simp at hge2
  · rename_i i₁ i₂; subst hsem₁
    have hc₂ := stack_mtr_netPushCount (stackNTVal Vals i₂) (hsem₂.2.2.1 [])
    have hp := netPushCount_perm (stackNTVal Vals i₂) hperm
    simp [netPushCount, opPushDelta] at hc₂ hp; linarith
  · rename_i i₁ i₂; subst hsem₁ hsem₂
    exact absurd (List.singleton_inj.mp (List.perm_singleton.mp hperm)) (mkPeek_ne_mkPush _ _)
  · rename_i i₁ i₂; subst hsem₁ hsem₂
    have heq := List.singleton_inj.mp (List.perm_singleton.mp hperm)
    simp only [mkPeek_inj] at heq
    exact congrArg StackNTIdx.peekNT (stackNTVal_injective Vals heq)

/-- Each word `w` is derived by at most one non-terminal of `stackCNFGrammar Vals`. -/
theorem stackCNFGrammar_functional {Vals : Finset V}
    {w : List (StackAlpha V)} {A₁ A₂ : StackNT Vals}
    (hd₁ : (stackCNFGrammar Vals).toCFG.Derives [.nonterminal A₁] (w.map .terminal))
    (hd₂ : (stackCNFGrammar Vals).toCFG.Derives [.nonterminal A₂] (w.map .terminal)) :
    A₁ = A₂ :=
  stackCNFGrammar_functional_perm List.Perm.rfl hd₁ hd₂

/-- Every walk `π : (frontierGraph H).Walk I₁ I₂` satisfies `I₁ ⊆ I₂` and
`I₁.val.map abs + Multiset.ofList π.label = I₂.val.map abs`. -/
theorem frontierWalk_label_multiset {M Arg Ret : Type*}
    {H : History Id P M Arg Ret} {I₁ I₂ : Finset (Operation Id P M Arg Ret)}
    (π : (frontierGraph H).Walk I₁ I₂) :
    I₁ ⊆ I₂ ∧ I₁.val.map Operation.abs + Multiset.ofList π.label = I₂.val.map Operation.abs := by
  classical
  induction π with
  | nil _ => simp
  | @cons J₁ J₂ J₃ b he _ ih =>
    obtain ⟨o, heo, rfl⟩ := mem_frontierGraph_edges.mp he
    obtain ⟨_, _, hoJ₁, hmem⟩ := mem_idealEdges.mp heo
    have hJ₂ : J₂ = insert o J₁ := by
      ext z; rw [Finset.mem_insert]; exact hmem z
    subst hJ₂
    obtain ⟨hsub, hms⟩ := ih
    refine ⟨(Finset.subset_insert o J₁).trans hsub, ?_⟩
    rw [Finset.insert_val_of_notMem hoJ₁, Multiset.map_cons, Multiset.cons_add] at hms
    rw [FinLabeledDigraph.Walk.label_cons, ← Multiset.cons_coe, Multiset.add_cons, hms]

/-- Any two walks between the same pair of ideals `(I₁, I₂)` in `frontierGraph H` have permuted
label sequences (`stack.tex:98, 220-222`). -/
theorem frontierWalk_label_perm {M Arg Ret : Type*}
    {H : History Id P M Arg Ret} {I₁ I₂ : Finset (Operation Id P M Arg Ret)}
    (π₁ π₂ : (frontierGraph H).Walk I₁ I₂) :
    π₁.label.Perm π₂.label := by
  have h₁ := (frontierWalk_label_multiset π₁).2
  have h₂ := (frontierWalk_label_multiset π₂).2
  exact Multiset.coe_eq_coe.mp (add_left_cancel (h₁.trans h₂.symm))

/-- **CYK Table Functionality (`|M(I₁, I₂)| ≤ 1`)** (`stack.tex:220-225`): in Algorithm 2 on
`frontierGraph H` with `stackCNFGrammar Vals`, every table entry with `I₂.card - I₁.card ≤ D` has
cardinality at most `1`. -/
theorem card_stack_cykTable_le_one
    [DecidableEq Id] [DecidableEq P] [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) (Vals : Finset V)
    {D : ℕ} {I₁ I₂ : Finset (Operation Id P StackMethod (Option V) (StackRet V))}
    (hspan : I₂.card - I₁.card ≤ D) :
    (cykDagTable (frontierGraph H) (stackCNFGrammar Vals) Finset.card D I₁ I₂).card ≤ 1 := by
  have hstrict : ∀ e ∈ (frontierGraph H).edges, e.1.card < e.2.2.card := by
    intro e he
    have hg := (isGradedPermDAG_frontierGraph H).grade_edge e he
    omega
  rw [Finset.card_le_one]
  intro A₁ hA₁ A₂ hA₂
  obtain ⟨π₁, hd₁⟩ := (mem_cykDagTable_iff (C := stackCNFGrammar Vals) hstrict hspan).mp hA₁
  obtain ⟨π₂, hd₂⟩ := (mem_cykDagTable_iff (C := stackCNFGrammar Vals) hstrict hspan).mp hA₂
  exact stackCNFGrammar_functional_perm (frontierWalk_label_perm π₁ π₂) hd₁ hd₂

/-- `O(1)` partial non-terminal combiner for `stackCNFGrammar Vals` (`stack.tex:220-228`). -/
def stackCombineNT {n : ℕ} (B₁ B₂ : StackNTIdx n) : Option (StackNTIdx n) :=
  match B₁, B₂ with
  | .eps, .eps => some .eps
  | .pushNT i₁, .track i₂ => if i₁ = i₂ then some .eps else none
  | .peekNT i₁, .track i₂ => if i₁ = i₂ then some (.track i₂) else none
  | .eps, .track i₂ => some (.track i₂)
  | _, _ => none

/-- `cnfRuleMul (stackCNFGrammar Vals)` reduces to single `O(1)` `stackCombineNT` lookups. -/
theorem mem_cnfRuleMul_stackCNFGrammar_iff {Vals : Finset V}
    {X₁ X₂ : Finset (StackNT Vals)} {A : StackNT Vals} :
    A ∈ cnfRuleMul (stackCNFGrammar Vals) X₁ X₂ ↔
      ∃ B₁ ∈ X₁, ∃ B₂ ∈ X₂, stackCombineNT B₁ B₂ = some A := by
  rw [mem_cnfRuleMul (C := stackCNFGrammar Vals)]
  constructor
  · rintro ⟨B₁, hB₁, B₂, hB₂, hnode⟩
    refine ⟨B₁, hB₁, B₂, hB₂, ?_⟩
    rcases mem_stackCNFGrammar_rules.mp hnode with h0 | ⟨i, h1 | h2 | h3 | h4 | h5 | h6⟩
    · cases h0; rfl
    · cases h1; simp [stackCombineNT]
    · cases h2; simp [stackCombineNT]
    · cases h3; rfl
    · cases h4
    · cases h5
    · cases h6
  · rintro ⟨B₁, hB₁, B₂, hB₂, hcomb⟩
    refine ⟨B₁, hB₁, B₂, hB₂, ?_⟩
    match B₁, B₂ with
    | .eps, .eps =>
      cases Option.some.inj hcomb
      exact mem_stackCNFGrammar_rules.mpr (Or.inl rfl)
    | .eps, .track i₂ =>
      cases Option.some.inj hcomb
      exact mem_stackCNFGrammar_rules.mpr (Or.inr ⟨i₂, Or.inr (Or.inr (Or.inl rfl))⟩)
    | .pushNT i₁, .track i₂ =>
      dsimp only [stackCombineNT] at hcomb
      split_ifs at hcomb with hii
      subst hii
      cases Option.some.inj hcomb
      exact mem_stackCNFGrammar_rules.mpr (Or.inr ⟨i₁, Or.inl rfl⟩)
    | .peekNT i₁, .track i₂ =>
      dsimp only [stackCombineNT] at hcomb
      split_ifs at hcomb with hii
      subst hii
      cases Option.some.inj hcomb
      exact mem_stackCNFGrammar_rules.mpr (Or.inr ⟨i₁, Or.inr (Or.inl rfl)⟩)
    | .eps, .pushNT _ | .eps, .peekNT _ | .track _, _
    | .pushNT _, .eps | .pushNT _, .pushNT _ | .pushNT _, .peekNT _
    | .peekNT _, .eps | .peekNT _, .pushNT _ | .peekNT _, .peekNT _ =>
      simp [stackCombineNT] at hcomb

/-- `O(1)` leaf-rule lookup for a single stack operation `op` in `stackCNFGrammar Vals`. -/
noncomputable def stackLeafNT [DecidableEq V] (Vals : Finset V) (op : StackAlpha V) :
    Option (StackNT Vals) :=
  match op.method, op.arg, op.ret with
  | .push, some v, .ok =>
    if hv : v ∈ Vals then some (.pushNT (Classical.choose (exists_stackNTVal_eq hv))) else none
  | .pop, none, .val v =>
    if hv : v ∈ Vals then some (.track (Classical.choose (exists_stackNTVal_eq hv))) else none
  | .peek, none, .val v =>
    if hv : v ∈ Vals then some (.peekNT (Classical.choose (exists_stackNTVal_eq hv))) else none
  | _, _, _ => none

theorem mem_leaf_stackCNFGrammar_iff [DecidableEq V] {Vals : Finset V}
    {A : StackNT Vals} {op : StackAlpha V} :
    .leaf A op ∈ (stackCNFGrammar Vals).rules ↔ stackLeafNT Vals op = some A := by
  rw [mem_stackCNFGrammar_rules]
  constructor
  · rintro (h0 | ⟨i, h1 | h2 | h3 | h4 | h5 | h6⟩)
    · cases h0
    · cases h1
    · cases h2
    · cases h3
    · cases h4
      have hv := stackNTVal_mem Vals i
      have hi : Classical.choose (exists_stackNTVal_eq hv) = i :=
        stackNTVal_injective Vals (Classical.choose_spec (exists_stackNTVal_eq hv))
      simp [stackLeafNT, hv, hi]
    · cases h5
      have hv := stackNTVal_mem Vals i
      have hi : Classical.choose (exists_stackNTVal_eq hv) = i :=
        stackNTVal_injective Vals (Classical.choose_spec (exists_stackNTVal_eq hv))
      simp [stackLeafNT, hv, hi]
    · cases h6
      have hv := stackNTVal_mem Vals i
      have hi : Classical.choose (exists_stackNTVal_eq hv) = i :=
        stackNTVal_injective Vals (Classical.choose_spec (exists_stackNTVal_eq hv))
      simp [stackLeafNT, hv, hi]
  · intro hleaf
    rcases op with ⟨mth, arg, ret⟩
    match mth, arg, ret with
    | .push, some v, .ok =>
      dsimp only [stackLeafNT] at hleaf
      by_cases hv : v ∈ Vals
      · simp only [hv, ↓reduceDIte, Option.some.injEq] at hleaf
        subst hleaf
        let idx := Classical.choose (exists_stackNTVal_eq hv)
        have hi : stackNTVal Vals idx = v := Classical.choose_spec (exists_stackNTVal_eq hv)
        refine Or.inr ⟨idx, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
        dsimp only; rw [hi]; rfl
      · simp only [hv, ↓reduceDIte] at hleaf; cases hleaf
    | .pop, none, .val v =>
      dsimp only [stackLeafNT] at hleaf
      by_cases hv : v ∈ Vals
      · simp only [hv, ↓reduceDIte, Option.some.injEq] at hleaf
        subst hleaf
        let idx := Classical.choose (exists_stackNTVal_eq hv)
        have hi : stackNTVal Vals idx = v := Classical.choose_spec (exists_stackNTVal_eq hv)
        refine Or.inr ⟨idx, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
        dsimp only; rw [hi]; rfl
      · simp only [hv, ↓reduceDIte] at hleaf; cases hleaf
    | .peek, none, .val v =>
      dsimp only [stackLeafNT] at hleaf
      by_cases hv : v ∈ Vals
      · simp only [hv, ↓reduceDIte, Option.some.injEq] at hleaf
        subst hleaf
        let idx := Classical.choose (exists_stackNTVal_eq hv)
        have hi : stackNTVal Vals idx = v := Classical.choose_spec (exists_stackNTVal_eq hv)
        refine Or.inr ⟨idx, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
        dsimp only; rw [hi]; rfl
      · simp only [hv, ↓reduceDIte] at hleaf; cases hleaf
    | .push, none, _ | .push, some _, .fail | .push, some _, .val _
    | .pop, some _, _ | .pop, none, .ok | .pop, none, .fail
    | .peek, some _, _ | .peek, none, .ok | .peek, none, .fail =>
      simp [stackLeafNT] at hleaf

/-- Optimized `O(|N_H|^3)` dynamic-programming table exploiting `|M(I₁, I₂)| ≤ 1` and `O(1)`
`stackCombineNT` / `stackLeafNT` transitions without iterating over `Vals` (`stack.tex:211-231`). -/
noncomputable def fastStackTable [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) (Vals : Finset V) :
    ℕ → Finset (Operation Id P StackMethod (Option V) (StackRet V)) →
      Finset (Operation Id P StackMethod (Option V) (StackRet V)) → Finset (StackNT Vals)
  | 0, _, _ => ∅
  | d + 1, I₁, I₂ =>
    if I₁.card ≤ I₂.card ∧ I₂.card - I₁.card = d + 1 then
      by
        classical
        exact
          ((I₂ \ I₁).biUnion fun o ↦
            if (I₁, o.abs, I₂) ∈ (frontierGraph H).edges then
              match stackLeafNT Vals o.abs with
              | some A => {A}
              | none => ∅
            else ∅) ∪
          ((frontierGraph H).nodes.biUnion fun I₃ ↦
            if I₁.card < I₃.card ∧ I₃.card < I₂.card then
              (fastStackTable H Vals d I₁ I₃).biUnion fun B₁ ↦
                (fastStackTable H Vals d I₃ I₂).biUnion fun B₂ ↦
                  match stackCombineNT B₁ B₂ with
                  | some A => {A}
                  | none => ∅
            else ∅)
    else
      fastStackTable H Vals d I₁ I₂

/-- Optimized `O(|N_H|^3)` decision procedure for `reducedStackSpec V`-reachability on
`frontierGraph H` (`stack.tex:229-231`). -/
noncomputable def fastStackReach [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) : Bool :=
  decide (.eps ∈ fastStackTable H (stackHistoryValues H) H.card ∅ H)

/-- Number of `(I₁, I₃, I₂)` `stackCombineNT` evaluations performed by `fastStackReach`:
`|N_H|^3`, independent of `|Vals_H|` (`stack.tex:229-231`). -/
def cubicStackReachSteps (numNodes : ℕ) : ℕ :=
  numNodes ^ 3

theorem fastStackTable_eq_of_span_le [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) (Vals : Finset V)
    {d D : ℕ} {I₁ I₂ : Finset (Operation Id P StackMethod (Option V) (StackRet V))}
    (hspan : I₂.card - I₁.card ≤ d) (hdD : d ≤ D) :
    fastStackTable H Vals D I₁ I₂ = fastStackTable H Vals d I₁ I₂ := by
  induction D with
  | zero =>
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hdD
    subst hd0
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hdD with rfl | hlt
    · rfl
    · have hk : d ≤ k := Nat.le_of_lt_succ hlt
      have hne : ¬ (I₁.card ≤ I₂.card ∧ I₂.card - I₁.card = k + 1) := by omega
      simp only [fastStackTable, hne, ↓reduceIte]
      exact ih hk

theorem mem_fastStackTable_iff [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) (Vals : Finset V) :
    ∀ {D : ℕ} {I₁ I₂ : Finset (Operation Id P StackMethod (Option V) (StackRet V))}
      {A : StackNT Vals},
      I₂.card - I₁.card ≤ D →
      (A ∈ fastStackTable H Vals D I₁ I₂ ↔
        ∃ π : (frontierGraph H).Walk I₁ I₂,
          (stackCNFGrammar Vals).toCFG.Derives [.nonterminal A] (π.label.map .terminal)) := by
  have hstrict : ∀ e ∈ (frontierGraph H).edges, e.1.card < e.2.2.card := by
    intro e he
    have hg := (isGradedPermDAG_frontierGraph H).grade_edge e he
    omega
  intro D
  induction D with
  | zero =>
    intro I₁ I₂ A hD
    simp only [fastStackTable, Finset.notMem_empty, false_iff]
    rintro ⟨π, hder⟩
    have hne : π.label ≠ [] := by
      intro h0
      rw [h0, List.map_nil] at hder
      have := ((stackCNFGrammar Vals).derives_nil_iff (A := A)).mp hder
      simp at this
    have hlt := (grade_le_and_lt_of_walk hstrict π).2 hne
    omega
  | succ d ih =>
    intro I₁ I₂ A hD
    rcases lt_or_eq_of_le hD with hlt | hspan_eq
    · have hle_d : I₂.card - I₁.card ≤ d := Nat.le_of_lt_succ hlt
      rw [fastStackTable_eq_of_span_le H Vals hle_d (Nat.le_succ d)]
      exact ih hle_d
    · have hle12 : I₁.card ≤ I₂.card := by omega
      have hcond : I₁.card ≤ I₂.card ∧ I₂.card - I₁.card = d + 1 := ⟨hle12, hspan_eq⟩
      simp only [fastStackTable, hcond, and_self, ↓reduceIte]
      classical
      rw [Finset.mem_union]
      constructor
      · rintro (hleaf_part | hnode_part)
        · obtain ⟨o, _, hmem⟩ := Finset.mem_biUnion.mp hleaf_part
          by_cases he : (I₁, o.abs, I₂) ∈ (frontierGraph H).edges
          · simp only [he, ↓reduceIte] at hmem
            cases hleaf : stackLeafNT Vals o.abs with
            | none => simp [hleaf] at hmem
            | some A' =>
              simp only [hleaf, Finset.mem_singleton] at hmem
              subst hmem
              refine ⟨FinLabeledDigraph.Walk.single he, ?_⟩
              rw [FinLabeledDigraph.Walk.label_single]
              exact ((stackCNFGrammar Vals).derives_iff_of_ne_nil (by simp)).mpr
                (Or.inl ⟨o.abs, rfl, mem_leaf_stackCNFGrammar_iff.mpr hleaf⟩)
          · simp only [he, ↓reduceIte] at hmem
            exact absurd hmem (Finset.notMem_empty _)
        · obtain ⟨I₃, _, hmem⟩ := Finset.mem_biUnion.mp hnode_part
          by_cases hlt3 : I₁.card < I₃.card ∧ I₃.card < I₂.card
          · simp only [hlt3, and_self, ↓reduceIte] at hmem
            obtain ⟨B₁, hB₁, hmem₂⟩ := Finset.mem_biUnion.mp hmem
            obtain ⟨B₂, hB₂, hcomb_mem⟩ := Finset.mem_biUnion.mp hmem₂
            cases hcomb : stackCombineNT B₁ B₂ with
            | none => simp [hcomb] at hcomb_mem
            | some A' =>
              simp only [hcomb, Finset.mem_singleton] at hcomb_mem
              subst hcomb_mem
              have hnode : .node A B₁ B₂ ∈ (stackCNFGrammar Vals).rules := by
                have hm : A ∈ cnfRuleMul (stackCNFGrammar Vals) {B₁} {B₂} :=
                  mem_cnfRuleMul_stackCNFGrammar_iff.mpr ⟨B₁, by simp, B₂, by simp, hcomb⟩
                obtain ⟨_, hb₁, _, hb₂, hr⟩ := (mem_cnfRuleMul (C := stackCNFGrammar Vals)).mp hm
                simp only [Finset.mem_singleton] at hb₁ hb₂
                subst hb₁ hb₂
                exact hr
              obtain ⟨π₁, hd₁⟩ := (ih (by omega)).mp hB₁
              obtain ⟨π₂, hd₂⟩ := (ih (by omega)).mp hB₂
              refine ⟨π₁.append π₂, ?_⟩
              rw [FinLabeledDigraph.Walk.label_append, List.map_append]
              have hr :
                  (Cslib.ChomskyNormalFormRule.node (T := StackAlpha V) A B₁ B₂).toContextFreeRule ∈
                  (stackCNFGrammar Vals).toCFG.rules :=
                (stackCNFGrammar Vals).mem_toCFG_rules.mpr (Or.inl ⟨_, hnode, rfl⟩)
              have hp := ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
              exact hp.trans_derives (hd₁.append hd₂)
          · simp only [hlt3, ↓reduceIte] at hmem
            exact absurd hmem (Finset.notMem_empty _)
      · rintro ⟨π, hder⟩
        have hne : π.label ≠ [] := by
          intro h0; rw [h0, List.map_nil] at hder
          have := ((stackCNFGrammar Vals).derives_nil_iff (A := A)).mp hder
          simp at this
        rcases ((stackCNFGrammar Vals).derives_iff_of_ne_nil hne).mp hder with
          ⟨a, hlbl_a, hleaf⟩ | ⟨B₁, B₂, w₁, w₂, hnode, hw₁, hw₂, happ, hd₁, hd₂⟩
        · left
          cases π with
          | nil _ => simp at hlbl_a
          | @cons _ _ _ b he rest =>
            simp only [FinLabeledDigraph.Walk.label_cons, List.cons.injEq] at hlbl_a
            rcases hlbl_a with ⟨rfl, hnil⟩
            cases rest with
            | cons _ _ => simp at hnil
            | nil _ =>
              obtain ⟨o, heo, rfl⟩ := mem_frontierGraph_edges.mp he
              obtain ⟨_, _, hoI₁, hmem⟩ := mem_idealEdges.mp heo
              have ho_sdiff : o ∈ I₂ \ I₁ :=
                Finset.mem_sdiff.mpr ⟨(hmem o).mpr (Or.inl rfl), hoI₁⟩
              have hl := mem_leaf_stackCNFGrammar_iff.mp hleaf
              exact Finset.mem_biUnion.mpr ⟨o, ho_sdiff, by simp [he, hl]⟩
        · right
          obtain ⟨I₃, π₁, π₂, hπ₁, hπ₂⟩ := π.split_of_label_append happ
          have hlt₁ : I₁.card < I₃.card := (grade_le_and_lt_of_walk hstrict π₁).2 (hπ₁ ▸ hw₁)
          have hlt₂ : I₃.card < I₂.card := (grade_le_and_lt_of_walk hstrict π₂).2 (hπ₂ ▸ hw₂)
          have hB₁ : B₁ ∈ fastStackTable H Vals d I₁ I₃ := (ih (by omega)).mpr ⟨π₁, hπ₁ ▸ hd₁⟩
          have hB₂ : B₂ ∈ fastStackTable H Vals d I₃ I₂ := (ih (by omega)).mpr ⟨π₂, hπ₂ ▸ hd₂⟩
          have hm : A ∈ cnfRuleMul (stackCNFGrammar Vals) {B₁} {B₂} :=
            (mem_cnfRuleMul (C := stackCNFGrammar Vals)).mpr ⟨B₁, by simp, B₂, by simp, hnode⟩
          obtain ⟨B₁', hb₁, B₂', hb₂, hcomb⟩ := mem_cnfRuleMul_stackCNFGrammar_iff.mp hm
          rw [Finset.mem_singleton] at hb₁ hb₂
          subst hb₁ hb₂
          refine Finset.mem_biUnion.mpr ⟨I₃, π₁.target_mem, ?_⟩
          simp only [hlt₁, hlt₂, and_self, ↓reduceIte]
          refine Finset.mem_biUnion.mpr ⟨B₁', hB₁, Finset.mem_biUnion.mpr ⟨B₂', hB₂, ?_⟩⟩
          rw [hcomb]; exact Finset.mem_singleton_self A

theorem fastStackTable_eq_cykDagTable
    [DecidableEq Id] [DecidableEq P] [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) (Vals : Finset V)
    {D : ℕ} {I₁ I₂ : Finset (Operation Id P StackMethod (Option V) (StackRet V))}
    (hspan : I₂.card - I₁.card ≤ D) :
    fastStackTable H Vals D I₁ I₂ =
      cykDagTable (frontierGraph H) (stackCNFGrammar Vals) Finset.card D I₁ I₂ := by
  have hstrict : ∀ e ∈ (frontierGraph H).edges, e.1.card < e.2.2.card := by
    intro e he
    have hg := (isGradedPermDAG_frontierGraph H).grade_edge e he
    omega
  ext A
  exact (mem_fastStackTable_iff H Vals hspan).trans
    (mem_cykDagTable_iff (C := stackCNFGrammar Vals) hstrict hspan).symm

/-- **Lemma 5.3 (Cubic `O(|N_H|^3)` Stack Reachability without `|Vals_H|`)** (`stack.tex:229-231`):
for any stack history `H`, `fastStackReach H` equals
`stackLin (stackCNFGrammar (stackHistoryValues H)) H` and decides `reducedStackSpec V`-reachability
on `frontierGraph H` with at most `1` non-terminal per table cell and
`cubicStackReachSteps |(frontierGraph H).nodes| = |(frontierGraph H).nodes|^3` `O(1)` non-terminal
combinations. -/
theorem lem_5_3_stack_cubic_reachability [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) :
    fastStackReach H = stackLin (stackCNFGrammar (stackHistoryValues H)) H ∧
    (fastStackReach H = true ↔
      LanguageReachable (frontierGraph H) (reducedStackSpec V) ∅ H) ∧
    (∀ I₁ I₂, (fastStackTable H (stackHistoryValues H) H.card I₁ I₂).card ≤ 1) ∧
    cubicStackReachSteps (frontierGraph H).nodes.card = (frontierGraph H).nodes.card ^ 3 := by
  have heq : fastStackReach H = stackLin (stackCNFGrammar (stackHistoryValues H)) H := by
    rw [Bool.eq_iff_iff, stackLin_eq_true_iff_cfg, languageReachable_iff]
    dsimp only [fastStackReach]
    rw [decide_eq_true_eq, mem_fastStackTable_iff H (stackHistoryValues H) (by simp)]
    exact ⟨fun ⟨π, h⟩ ↦ ⟨π, (ContextFreeGrammar.mem_language_iff _ _).mpr h⟩,
      fun ⟨π, h⟩ ↦ ⟨π, (ContextFreeGrammar.mem_language_iff _ _).mp h⟩⟩
  refine ⟨heq, heq.symm ▸ prop_5_3_frontierGraph_reach_iff H, fun I₁ I₂ ↦ ?_, rfl⟩
  by_cases hspan : I₂.card - I₁.card ≤ H.card
  · classical
    rw [fastStackTable_eq_cykDagTable H (stackHistoryValues H) hspan]
    exact card_stack_cykTable_le_one H (stackHistoryValues H) hspan
  · have hempty : ∀ d : ℕ, d < I₂.card - I₁.card →
        fastStackTable H (stackHistoryValues H) d I₁ I₂ = ∅ := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ k ih =>
        intro hlt
        have hne : ¬ (I₁.card ≤ I₂.card ∧ I₂.card - I₁.card = k + 1) := by omega
        simp only [fastStackTable, hne, ↓reduceIte]
        exact ih (by omega)
    rw [hempty H.card (by omega)]
    simp

/-- Active left-child non-terminal predicate `{S_ε, S_{push(v)}, S_{peek(v)}}`
(`app_stack.tex:9`). -/
def isLeftStackNT {n : ℕ} (nt : StackNTIdx n) : Bool :=
  match nt with
  | .eps | .pushNT _ | .peekNT _ => true
  | .track _ => false

/-- Active right-child non-terminal predicate `{S_ε, S_v}` (`app_stack.tex:10`). -/
def isRightStackNT {n : ℕ} (nt : StackNTIdx n) : Bool :=
  match nt with
  | .eps | .track _ => true
  | .pushNT _ | .peekNT _ => false

/-- Every binary production `.node A B₁ B₂` of `stackCNFGrammar Vals` has `isLeftStackNT B₁ = true`
and `isRightStackNT B₂ = true` (`app_stack.tex:32-38`). -/
theorem isLeft_and_isRight_of_mem_stackCNFGrammar_node {Vals : Finset V}
    {A B₁ B₂ : StackNT Vals} (h : .node A B₁ B₂ ∈ (stackCNFGrammar Vals).rules) :
    isLeftStackNT B₁ = true ∧ isRightStackNT B₂ = true := by
  rcases mem_stackCNFGrammar_rules.mp h with h0 | ⟨i, h1 | h2 | h3 | h4 | h5 | h6⟩
  · cases h0; exact ⟨rfl, rfl⟩
  · cases h1; exact ⟨rfl, rfl⟩
  · cases h2; exact ⟨rfl, rfl⟩
  · cases h3; exact ⟨rfl, rfl⟩
  · cases h4
  · cases h5
  · cases h6

/-- **Lemma B.1 (`app_stack.tex:4-12`)**: for any well-formed stack history `H`, finite value set
`Vals`, and ideal `I₁ ∈ historyIdeals H`, let `M⁺(U, W)` be the transitive-closure CYK table
`cykDagTable (frontierGraph H) (stackCNFGrammar Vals) Finset.card H.card U W`. Then:
1. `|⋃_{I₂ ∈ historyIdeals H} {nt ∈ M⁺(I₁, I₂) | isLeftStackNT nt}| ≤ H.procs.card + 1`, and
2. `|⋃_{I₂ ∈ historyIdeals H} {nt ∈ M⁺(I₂, I₁) | isRightStackNT nt}| ≤ H.procs.card + 1`. -/
theorem lem_B_1_tran_clo_card
    [DecidableEq Id] [DecidableEq P] [DecidableEq V]
    {H : History Id P StackMethod (Option V) (StackRet V)} (hH : H.WellFormed)
    (Vals : Finset V)
    {I₁ : Finset (Operation Id P StackMethod (Option V) (StackRet V))}
    (hI₁ : I₁ ∈ historyIdeals H) :
    let Mplus := cykDagTable (frontierGraph H) (stackCNFGrammar Vals) Finset.card H.card
    ((historyIdeals H).biUnion fun I₂ ↦
      (Mplus I₁ I₂).filter fun nt ↦ isLeftStackNT nt = true).card ≤ H.procs.card + 1 ∧
    ((historyIdeals H).biUnion fun I₂ ↦
      (Mplus I₂ I₁).filter fun nt ↦ isRightStackNT nt = true).card ≤ H.procs.card + 1 := by
  intro Mplus
  have hstrict : ∀ e ∈ (frontierGraph H).edges, e.1.card < e.2.2.card := by
    intro e he
    have hg := (isGradedPermDAG_frontierGraph H).grade_edge e he
    omega
  have hI₁_ideal : IsFinsetIdeal happensBefore H I₁ := mem_idealsFinset.mp hI₁
  constructor
  · let outOps : Finset (Operation Id P StackMethod (Option V) (StackRet V)) :=
      (H \ I₁).filter fun o ↦ insert o I₁ ∈ historyIdeals H
    have hout_card : outOps.card ≤ H.procs.card := by
      have hinj :
          Set.InjOn Operation.proc
            (outOps : Set (Operation Id P StackMethod (Option V) (StackRet V))) := by
        intro o₁ ho₁ o₂ ho₂ hproc
        by_contra hne
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, mem_historyIdeals_iff] at ho₁ ho₂
        rcases hH.proc_disjoint o₁ ho₁.1.1 o₂ ho₂.1.1 hne hproc with h12 | h21
        · have hmem := (isFinsetIdeal_iff.mp ho₂.2).2 o₁ ho₁.1.1 o₂
            (Finset.mem_insert_self o₂ I₁) h12
          rcases Finset.mem_insert.mp hmem with heq | hI₁_mem
          · exact hne heq
          · exact ho₁.1.2 hI₁_mem
        · have hmem := (isFinsetIdeal_iff.mp ho₁.2).2 o₂ ho₂.1.1 o₁
            (Finset.mem_insert_self o₁ I₁) h21
          rcases Finset.mem_insert.mp hmem with heq | hI₁_mem
          · exact hne heq.symm
          · exact ho₂.1.2 hI₁_mem
      calc
        outOps.card = (outOps.image Operation.proc).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ H.procs.card := Finset.card_le_card (Finset.image_subset_image
            (fun o ho ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp ho).1).1))
    let mapOut (o : Operation Id P StackMethod (Option V) (StackRet V)) : Finset (StackNT Vals) :=
      match o.method, o.arg, o.ret with
      | .push, some v, .ok =>
        if hv : v ∈ Vals then {.pushNT (Classical.choose (exists_stackNTVal_eq hv))} else ∅
      | .peek, none, .val v =>
        if hv : v ∈ Vals then {.peekNT (Classical.choose (exists_stackNTVal_eq hv))} else ∅
      | _, _, _ => ∅
    have hmapOut_le1 : ∀ o, (mapOut o).card ≤ 1 := by
      intro o
      rcases o with ⟨_, _, mth, arg, ret, _, _, _⟩
      cases mth <;> cases arg <;> cases ret <;> dsimp only [mapOut] <;>
        (try split_ifs) <;> simp
    have hsub : ((historyIdeals H).biUnion fun I₂ ↦
        (Mplus I₁ I₂).filter fun nt ↦ isLeftStackNT nt = true) ⊆
        insert .eps (outOps.biUnion mapOut) := by
      intro nt hnt
      obtain ⟨I₂, hI₂, hnt_f⟩ := Finset.mem_biUnion.mp hnt
      obtain ⟨hnt_M, hleft⟩ := Finset.mem_filter.mp hnt_f
      have hI₂_sub : I₂ ⊆ H := (isFinsetIdeal_iff.mp (mem_idealsFinset.mp hI₂)).1
      have hspan : I₂.card - I₁.card ≤ H.card :=
        (Nat.sub_le _ _).trans (Finset.card_le_card hI₂_sub)
      obtain ⟨π, hder⟩ := (mem_cykDagTable_iff (C := stackCNFGrammar Vals) hstrict hspan).mp hnt_M
      obtain ⟨_, hsem⟩ := stackCNFGrammar_derives_sound π.label.length nt π.label rfl hder
      cases nt with
      | eps => exact Finset.mem_insert_self _ _
      | track _ => simp [isLeftStackNT] at hleft
      | pushNT i =>
        dsimp only at hsem
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ?_)
        cases π with
        | nil _ => simp at hsem
        | @cons _ J _ b he _ =>
          simp only [FinLabeledDigraph.Walk.label_cons, List.cons.injEq] at hsem
          obtain ⟨o, heo, rfl⟩ := mem_frontierGraph_edges.mp he
          obtain ⟨_, hJ_id, hoI₁, hmem⟩ := mem_idealEdges.mp heo
          have hJ_eq : J = insert o I₁ := by ext z; rw [Finset.mem_insert]; exact hmem z
          have hoH : o ∈ H := (isFinsetIdeal_iff.mp hJ_id).1 ((hmem o).mpr (Or.inl rfl))
          have ho_out : o ∈ outOps := Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hoH, hoI₁⟩, mem_idealsFinset.mpr (hJ_eq ▸ hJ_id)⟩
          refine ⟨o, ho_out, ?_⟩
          have hm := congrArg AbstractOp.method hsem.1
          have ha := congrArg AbstractOp.arg hsem.1
          have hr := congrArg AbstractOp.ret hsem.1
          simp only [Operation.abs_method, Operation.abs_arg, Operation.abs_ret, mkPush_method,
            mkPush_arg, mkPush_ret] at hm ha hr
          have hv := stackNTVal_mem Vals i
          have hi : Classical.choose (exists_stackNTVal_eq hv) = i :=
            stackNTVal_injective Vals (Classical.choose_spec (exists_stackNTVal_eq hv))
          simp [mapOut, hm, ha, hr, hv, hi]
      | peekNT i =>
        dsimp only at hsem
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ?_)
        cases π with
        | nil _ => simp at hsem
        | @cons _ J _ b he _ =>
          simp only [FinLabeledDigraph.Walk.label_cons, List.cons.injEq] at hsem
          obtain ⟨o, heo, rfl⟩ := mem_frontierGraph_edges.mp he
          obtain ⟨_, hJ_id, hoI₁, hmem⟩ := mem_idealEdges.mp heo
          have hJ_eq : J = insert o I₁ := by ext z; rw [Finset.mem_insert]; exact hmem z
          have hoH : o ∈ H := (isFinsetIdeal_iff.mp hJ_id).1 ((hmem o).mpr (Or.inl rfl))
          have ho_out : o ∈ outOps := Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hoH, hoI₁⟩, mem_idealsFinset.mpr (hJ_eq ▸ hJ_id)⟩
          refine ⟨o, ho_out, ?_⟩
          have hm := congrArg AbstractOp.method hsem.1
          have ha := congrArg AbstractOp.arg hsem.1
          have hr := congrArg AbstractOp.ret hsem.1
          simp only [Operation.abs_method, Operation.abs_arg, Operation.abs_ret, mkPeek_method,
            mkPeek_arg, mkPeek_ret] at hm ha hr
          have hv := stackNTVal_mem Vals i
          have hi : Classical.choose (exists_stackNTVal_eq hv) = i :=
            stackNTVal_injective Vals (Classical.choose_spec (exists_stackNTVal_eq hv))
          simp [mapOut, hm, ha, hr, hv, hi]
    have hbi_le : (outOps.biUnion mapOut).card ≤ outOps.card := by
      induction outOps using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha]
        calc
          (mapOut a ∪ s.biUnion mapOut).card ≤ (mapOut a).card + (s.biUnion mapOut).card :=
            Finset.card_union_le _ _
          _ ≤ 1 + s.card := Nat.add_le_add (hmapOut_le1 a) ih
          _ = s.card + 1 := Nat.add_comm _ _
    calc
      ((historyIdeals H).biUnion fun I₂ ↦
          (Mplus I₁ I₂).filter fun nt ↦ isLeftStackNT nt = true).card
        ≤ (insert .eps (outOps.biUnion mapOut)).card := Finset.card_le_card hsub
      _ ≤ (outOps.biUnion mapOut).card + 1 := Finset.card_insert_le _ _
      _ ≤ outOps.card + 1 := Nat.add_le_add_right hbi_le 1
      _ ≤ H.procs.card + 1 := Nat.add_le_add_right hout_card 1
  · let inOps := historyFrontier I₁
    have hin_card : inOps.card ≤ H.procs.card :=
      card_frontierOf_le_chains hH.isChainDisjoint (isFinsetIdeal_iff.mp hI₁_ideal).1
    let mapIn (o : Operation Id P StackMethod (Option V) (StackRet V)) : Finset (StackNT Vals) :=
      match o.ret with
      | .val v =>
        if hv : v ∈ Vals then {.track (Classical.choose (exists_stackNTVal_eq hv))} else ∅
      | _ => ∅
    have hmapIn_le1 : ∀ o, (mapIn o).card ≤ 1 := by
      intro o
      dsimp only [mapIn]
      cases o.ret with
      | ok => simp
      | fail => simp
      | val v =>
        by_cases hv : v ∈ Vals <;> simp [hv]
    have hsub : ((historyIdeals H).biUnion fun I₂ ↦
        (Mplus I₂ I₁).filter fun nt ↦ isRightStackNT nt = true) ⊆
        insert .eps (inOps.biUnion mapIn) := by
      intro nt hnt
      obtain ⟨I₂, _, hnt_f⟩ := Finset.mem_biUnion.mp hnt
      obtain ⟨hnt_M, hright⟩ := Finset.mem_filter.mp hnt_f
      have hspan : I₁.card - I₂.card ≤ H.card :=
        (Nat.sub_le _ _).trans (Finset.card_le_card (isFinsetIdeal_iff.mp hI₁_ideal).1)
      obtain ⟨π, hder⟩ := (mem_cykDagTable_iff (C := stackCNFGrammar Vals) hstrict hspan).mp hnt_M
      obtain ⟨_, hsem⟩ := stackCNFGrammar_derives_sound π.label.length nt π.label rfl hder
      cases nt with
      | eps => exact Finset.mem_insert_self _ _
      | pushNT _ => simp [isRightStackNT] at hright
      | peekNT _ => simp [isRightStackNT] at hright
      | track i =>
        dsimp only at hsem
        obtain ⟨_, _, _, w₀, hlbl_eq, _⟩ := hsem
        obtain ⟨I₃, _, π_last, _, hlast_lbl⟩ := π.split_of_label_append hlbl_eq
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ?_)
        cases π_last with
        | nil _ => simp at hlast_lbl
        | @cons _ J _ b he rest =>
          simp only [FinLabeledDigraph.Walk.label_cons, List.cons.injEq] at hlast_lbl
          rcases hlast_lbl with ⟨hb, hrest_nil⟩
          cases rest with
          | cons _ _ => simp at hrest_nil
          | nil _ =>
            obtain ⟨o, heo, rfl⟩ := mem_frontierGraph_edges.mp he
            have ho_fr : o ∈ inOps :=
              mem_frontierOf_of_mem_idealEdges (fun x _ ↦ happensBefore_irrefl x) heo
            refine ⟨o, ho_fr, ?_⟩
            have hr := congrArg AbstractOp.ret hb
            simp only [Operation.abs_ret, mkPop_ret] at hr
            have hv := stackNTVal_mem Vals i
            have hi : Classical.choose (exists_stackNTVal_eq hv) = i :=
              stackNTVal_injective Vals (Classical.choose_spec (exists_stackNTVal_eq hv))
            simp [mapIn, hr, hv, hi]
    have hbi_le : (inOps.biUnion mapIn).card ≤ inOps.card := by
      induction inOps using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha]
        calc
          (mapIn a ∪ s.biUnion mapIn).card ≤ (mapIn a).card + (s.biUnion mapIn).card :=
            Finset.card_union_le _ _
          _ ≤ 1 + s.card := Nat.add_le_add (hmapIn_le1 a) ih
          _ = s.card + 1 := Nat.add_comm _ _
    calc
      ((historyIdeals H).biUnion fun I₂ ↦
          (Mplus I₂ I₁).filter fun nt ↦ isRightStackNT nt = true).card
        ≤ (insert .eps (inOps.biUnion mapIn)).card := Finset.card_le_card hsub
      _ ≤ (inOps.biUnion mapIn).card + 1 := Finset.card_insert_le _ _
      _ ≤ inOps.card + 1 := Nat.add_le_add_right hbi_le 1
      _ ≤ H.procs.card + 1 := Nat.add_le_add_right hin_card 1

end FunctionalityAndLemma53AndB1

section TransitiveClosureAndBMMReduction

variable {Id P V : Type*}

/-- Non-associative grammar matrix powers `M^{(i)}` (`app_stack_subcubic.tex:21-23`). -/
def cnfMatPow {Node α : Type*} [DecidableEq Node] [DecidableEq α]
    (G : FinLabeledDigraph Node α) (C : Cslib.ChomskyNormalFormGrammar α) [DecidableEq C.NT] :
    (i : ℕ) → Node → Node → Finset C.NT
  | 0 => fun _ _ ↦ ∅
  | 1 => oneStepMatrix G C
  | m + 2 => fun u w ↦
    Finset.univ.biUnion fun j : Fin (m + 1) ↦
      cnfMatMul G C (cnfMatPow G C (j.val + 1)) (cnfMatPow G C (m + 1 - j.val)) u w
termination_by i => i
decreasing_by
  all_goals
    have := j.isLt
    omega

/-- Transitive closure `M⁺ = ⋃_{1 ≤ i ≤ N} M^{(i)}` (`app_stack_subcubic.tex:16-19`). -/
def cnfTransClo {Node α : Type*} [DecidableEq Node] [DecidableEq α]
    (G : FinLabeledDigraph Node α) (C : Cslib.ChomskyNormalFormGrammar α) [DecidableEq C.NT]
    (N : ℕ) (u w : Node) : Finset C.NT :=
  (Finset.range N).biUnion fun j ↦ cnfMatPow G C (j + 1) u w

/-- On `frontierGraph H`, every walk `π : Walk I₁ I₂` satisfies `I₁.card + π.length = I₂.card`. -/
theorem frontierWalk_card_add_length {M Arg Ret : Type*}
    {H : History Id P M Arg Ret} {I₁ I₂ : Finset (Operation Id P M Arg Ret)}
    (π : (frontierGraph H).Walk I₁ I₂) :
    I₁.card + π.length = I₂.card := by
  induction π with
  | nil _ => simp
  | @cons J₁ J₂ _ a he _ ih =>
    have hg := (isGradedPermDAG_frontierGraph H).grade_edge (J₁, a, J₂) he
    dsimp only at hg
    simp only [FinLabeledDigraph.Walk.length_cons]
    omega

/-- Exact characterization of `cnfMatPow G C i u w` for any CNF grammar with `nilRule = false`:
`A ∈ M^{(i)}(u, w)` iff `1 ≤ i` and there exists a walk of length `i` from `u` to `w` whose label
is derived from `A`. -/
theorem mem_cnfMatPow_iff {Node α : Type*} [DecidableEq Node] [DecidableEq α]
    {G : FinLabeledDigraph Node α} (C : Cslib.ChomskyNormalFormGrammar α) [DecidableEq C.NT]
    (_hnil : C.nilRule = false) :
    ∀ (i : ℕ) {u w : Node} {A : C.NT},
      A ∈ cnfMatPow G C i u w ↔
        1 ≤ i ∧ ∃ π : G.Walk u w, π.length = i ∧
          C.toCFG.Derives [.nonterminal A] (π.label.map .terminal) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro u w A
    rcases i with _ | _ | m
    · rw [cnfMatPow]
      simp
    · rw [cnfMatPow, mem_oneStepMatrix C]
      simp only [le_refl, true_and]
      constructor
      · rintro ⟨a, he, hleaf⟩
        refine ⟨FinLabeledDigraph.Walk.single he, rfl, ?_⟩
        rw [FinLabeledDigraph.Walk.label_single]
        exact (C.derives_iff_of_ne_nil (by simp)).mpr (Or.inl ⟨a, rfl, hleaf⟩)
      · rintro ⟨π, hlen1, hder⟩
        cases π with
        | nil _ => simp at hlen1
        | @cons _ _ _ a he rest =>
          cases rest with
          | cons _ _ => simp at hlen1
          | nil _ =>
            simp only [FinLabeledDigraph.Walk.label_cons, FinLabeledDigraph.Walk.label_nil] at hder
            rcases (C.derives_iff_of_ne_nil (w := [a]) (by simp)).mp hder with
              ⟨b, hab, hleaf⟩ | ⟨_, _, w₁, w₂, _, hw₁, hw₂, happ, _, _⟩
            · simp only [List.singleton_inj] at hab
              subst hab
              exact ⟨a, he, hleaf⟩
            · exfalso
              have hlen_app := congrArg List.length happ
              have := List.length_pos_iff_ne_nil.mpr hw₁
              have := List.length_pos_iff_ne_nil.mpr hw₂
              simp at hlen_app
              omega
    · rw [cnfMatPow]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_cnfMatMul C]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, mid, _, B₁, hB₁, B₂, hB₂, hnode⟩
        have hj1 : j.val + 1 < m + 2 := by have := j.isLt; omega
        have hj2 : m + 1 - j.val < m + 2 := by omega
        obtain ⟨_, π₁, hlen₁, hd₁⟩ := (ih (j.val + 1) hj1).mp hB₁
        obtain ⟨_, π₂, hlen₂, hd₂⟩ := (ih (m + 1 - j.val) hj2).mp hB₂
        refine ⟨by omega, π₁.append π₂, ?_, ?_⟩
        · have hlen_app : (π₁.append π₂).length = π₁.length + π₂.length := by
            rw [← FinLabeledDigraph.Walk.length_label, ← FinLabeledDigraph.Walk.length_label,
              ← FinLabeledDigraph.Walk.length_label, FinLabeledDigraph.Walk.label_append,
              List.length_append]
          rw [hlen_app, hlen₁, hlen₂]
          have := j.isLt
          omega
        · rw [FinLabeledDigraph.Walk.label_append, List.map_append]
          have hr : (Cslib.ChomskyNormalFormRule.node (T := α) A B₁ B₂).toContextFreeRule ∈
              C.toCFG.rules := C.mem_toCFG_rules.mpr (Or.inl ⟨_, hnode, rfl⟩)
          have hp := ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
          exact hp.trans_derives (hd₁.append hd₂)
      · rintro ⟨_, π, hlen, hder⟩
        have hlbl_ne : π.label ≠ [] := by
          intro h0
          have := π.length_label
          rw [h0, hlen] at this
          simp at this
        rcases (C.derives_iff_of_ne_nil hlbl_ne).mp hder with
          ⟨a, ha, _⟩ | ⟨B₁, B₂, w₁, w₂, hnode, hw₁, hw₂, happ, hd₁, hd₂⟩
        · exfalso
          have := π.length_label
          rw [ha, hlen, List.length_singleton] at this
          omega
        · obtain ⟨mid, π₁, π₂, hπ₁, hπ₂⟩ := π.split_of_label_append happ
          have hlen₁_pos : 1 ≤ π₁.length := by
            rw [← π₁.length_label, hπ₁]
            exact List.length_pos_iff_ne_nil.mpr hw₁
          have hlen₂_pos : 1 ≤ π₂.length := by
            rw [← π₂.length_label, hπ₂]
            exact List.length_pos_iff_ne_nil.mpr hw₂
          have hsum : π₁.length + π₂.length = m + 2 := by
            rw [← π₁.length_label, ← π₂.length_label, hπ₁, hπ₂, ← List.length_append,
              ← happ, π.length_label, hlen]
          let j : Fin (m + 1) := ⟨π₁.length - 1, by omega⟩
          have hj1 : j.val + 1 = π₁.length := by dsimp [j]; omega
          have hj2 : m + 1 - j.val = π₂.length := by dsimp [j]; omega
          refine ⟨j, mid, π₁.target_mem, B₁, ?_, B₂, ?_, hnode⟩
          · exact (ih (j.val + 1) (by omega)).mpr ⟨by omega, π₁, hj1.symm, hπ₁ ▸ hd₁⟩
          · exact (ih (m + 1 - j.val) (by omega)).mpr ⟨by omega, π₂, hj2.symm, hπ₂ ▸ hd₂⟩

/-- `cnfTransClo` on `frontierGraph H` coincides identically with the Algorithm 2 recognition table
`cykDagTable` (`app_stack_subcubic.tex:24`). -/
theorem cnfTransClo_eq_cykDagTable
    [DecidableEq Id] [DecidableEq P] [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) (Vals : Finset V)
    {I₁ I₂ : Finset (Operation Id P StackMethod (Option V) (StackRet V))}
    (hspan : I₂.card - I₁.card ≤ H.card) :
    cnfTransClo (frontierGraph H) (stackCNFGrammar Vals) H.card I₁ I₂ =
      cykDagTable (frontierGraph H) (stackCNFGrammar Vals) Finset.card H.card I₁ I₂ := by
  have hstrict : ∀ e ∈ (frontierGraph H).edges, e.1.card < e.2.2.card := by
    intro e he
    have hg := (isGradedPermDAG_frontierGraph H).grade_edge e he
    omega
  ext A
  rw [cnfTransClo, Finset.mem_biUnion, mem_cykDagTable_iff (C :=
    stackCNFGrammar Vals) hstrict hspan]
  constructor
  · rintro ⟨j, _, hpow⟩
    obtain ⟨_, π, _, hder⟩ := (mem_cnfMatPow_iff (C := stackCNFGrammar Vals) rfl (j + 1)).mp hpow
    exact ⟨π, hder⟩
  · rintro ⟨π, hder⟩
    have hne : π.label ≠ [] := by
      intro h0
      rw [h0, List.map_nil] at hder
      have := ((stackCNFGrammar Vals).derives_nil_iff (A := A)).mp hder
      simp at this
    have hlen_pos : 1 ≤ π.length := by
      rw [← π.length_label]
      exact List.length_pos_iff_ne_nil.mpr hne
    have hcard := frontierWalk_card_add_length π
    have hlen_le : π.length ≤ H.card := by omega
    refine ⟨π.length - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have hsub1 : π.length - 1 + 1 = π.length := by omega
    rw [hsub1]
    exact (mem_cnfMatPow_iff (C := stackCNFGrammar Vals) rfl π.length).mpr
      ⟨hlen_pos, π, rfl, hder⟩

/-- Decision procedure for `reducedStackSpec V`-reachability via transitive closure `M⁺`
(`app_stack_subcubic.tex:24-32`). -/
noncomputable def stackReachViaTransClo [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) : Bool := by
  classical
  exact decide (.eps ∈
    cnfTransClo (frontierGraph H) (stackCNFGrammar (stackHistoryValues H)) H.card ∅ H)

/-- Cost model `TransClo_stack(N, k) + N^2` of reducing `Reach_stack(N, k)` to
`TransClo_stack(N, k)` plus `O(N^2)` one-step matrix initialization
(`app_stack_subcubic.tex:25-32`). -/
def stackReachViaTransCloSteps (transCloSteps numNodes : ℕ) : ℕ :=
  transCloSteps + numNodes ^ 2

/-- **Lemma A.1 (`lem_A_1_lt_reduce`, `app_stack_subcubic.tex:30-32`)**: `stackReachViaTransClo H`
equals `stackLin (stackCNFGrammar (stackHistoryValues H)) H` and decides
`reducedStackSpec V`-reachability on `frontierGraph H` with `N^2` initialization overhead. -/
theorem lem_A_1_lt_reduce [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) (transCloSteps : ℕ) :
    stackReachViaTransClo H = stackLin (stackCNFGrammar (stackHistoryValues H)) H ∧
    (stackReachViaTransClo H = true ↔
      LanguageReachable (frontierGraph H) (reducedStackSpec V) ∅ H) ∧
    stackReachViaTransCloSteps transCloSteps (frontierGraph H).nodes.card =
      transCloSteps + (frontierGraph H).nodes.card ^ 2 := by
  have hstrict : ∀ e ∈ (frontierGraph H).edges, e.1.card < e.2.2.card := by
    intro e he
    have hg := (isGradedPermDAG_frontierGraph H).grade_edge e he
    omega
  have heq : stackReachViaTransClo H = stackLin (stackCNFGrammar (stackHistoryValues H)) H := by
    classical
    rw [Bool.eq_iff_iff, stackLin_eq_true_iff_cfg, languageReachable_iff]
    change decide (.eps ∈
      cnfTransClo (frontierGraph H) (stackCNFGrammar (stackHistoryValues H)) H.card ∅ H) = true ↔ _
    rw [decide_eq_true_eq, cnfTransClo_eq_cykDagTable H (stackHistoryValues H) (by simp),
      mem_cykDagTable_iff (C := stackCNFGrammar (stackHistoryValues H)) hstrict (by simp)]
    exact ⟨fun ⟨π, h⟩ ↦ ⟨π, (ContextFreeGrammar.mem_language_iff _ _).mpr h⟩,
      fun ⟨π, h⟩ ↦ ⟨π, (ContextFreeGrammar.mem_language_iff _ _).mp h⟩⟩
  exact ⟨heq, heq.symm ▸ prop_5_3_frontierGraph_reach_iff H, rfl⟩

/-- Dimension `2kN + 2N` of the boolean matrix reduction (`app_stack_subcubic.tex:53-56`). -/
@[expose]
def bmmDim (k N : ℕ) : ℕ :=
  2 * k * N + 2 * N

/-- Formula for `bmmDim k N`. -/
theorem bmmDim_eq (k N : ℕ) : bmmDim k N = 2 * k * N + 2 * N :=
  rfl

/-- Standard Boolean Matrix Multiplication `(A ⊗_Bool B)(r, c) = ⋁_s (A(r, s) ∧ B(s, c))`. -/
def boolMatMul {d : ℕ} (A B : Fin d → Fin d → Bool) (r c : Fin d) : Bool :=
  decide (∃ s : Fin d, A r s = true ∧ B s c = true)

/-- Active left non-terminal list at ideal `I₁` for a table `M₁` (`app_stack.tex:37-40`). -/
noncomputable def activeLeftNTs
    (H : History Id P StackMethod (Option V) (StackRet V)) (Vals : Finset V)
    (M₁ : Finset (Operation Id P StackMethod (Option V) (StackRet V)) →
      Finset (Operation Id P StackMethod (Option V) (StackRet V)) → Finset (StackNT Vals))
    (I₁ : Finset (Operation Id P StackMethod (Option V) (StackRet V))) :
    List (StackNT Vals) :=
  ((historyIdeals H).biUnion fun I₃ ↦
    (M₁ I₁ I₃).filter fun nt ↦ isLeftStackNT nt = true).toList

/-- Active right non-terminal list at ideal `I₂` for a table `M₂` (`app_stack.tex:32-36`). -/
noncomputable def activeRightNTs
    (H : History Id P StackMethod (Option V) (StackRet V)) (Vals : Finset V)
    (M₂ : Finset (Operation Id P StackMethod (Option V) (StackRet V)) →
      Finset (Operation Id P StackMethod (Option V) (StackRet V)) → Finset (StackNT Vals))
    (I₂ : Finset (Operation Id P StackMethod (Option V) (StackRet V))) :
    List (StackNT Vals) :=
  ((historyIdeals H).biUnion fun I₃ ↦
    (M₂ I₃ I₂).filter fun nt ↦ isRightStackNT nt = true).toList

/-- Left boolean matrix encoding `M'_1` of dimension `(2kN + 2N) × (2kN + 2N)`
(`app_stack.tex:37-41`): row `u * (k + 1) + s` encodes `(idList[u], (activeLeftNTs ...)[s])`, and
column `c` encodes intermediate ideal `idList[c]`. -/
noncomputable def encodeStackLeft [DecidableEq P]
    (H : History Id P StackMethod (Option V) (StackRet V)) (Vals : Finset V)
    (M₁ : Finset (Operation Id P StackMethod (Option V) (StackRet V)) →
      Finset (Operation Id P StackMethod (Option V) (StackRet V)) → Finset (StackNT Vals)) :
    Fin (bmmDim H.procs.card (historyIdeals H).card) →
      Fin (bmmDim H.procs.card (historyIdeals H).card) → Bool :=
  let k := H.procs.card
  let idList := (historyIdeals H).toList
  fun r c ↦
    let u := r.val / (k + 1)
    let s := r.val % (k + 1)
    if hu : u < idList.length then
      let lnts := activeLeftNTs H Vals M₁ idList[u]
      if hs : s < lnts.length then
        if hc : c.val < idList.length then
          decide (lnts[s] ∈ M₁ idList[u] idList[c.val])
        else false
      else false
    else false

/-- Right boolean matrix encoding `M'_2` of dimension `(2kN + 2N) × (2kN + 2N)`
(`app_stack.tex:32-41`): row `r` encodes intermediate ideal `idList[r]`, and column
`w * (k + 1) + t` encodes `(idList[w], (activeRightNTs ...)[t])`. -/
noncomputable def encodeStackRight [DecidableEq P]
    (H : History Id P StackMethod (Option V) (StackRet V)) (Vals : Finset V)
    (M₂ : Finset (Operation Id P StackMethod (Option V) (StackRet V)) →
      Finset (Operation Id P StackMethod (Option V) (StackRet V)) → Finset (StackNT Vals)) :
    Fin (bmmDim H.procs.card (historyIdeals H).card) →
      Fin (bmmDim H.procs.card (historyIdeals H).card) → Bool :=
  let k := H.procs.card
  let idList := (historyIdeals H).toList
  fun r c ↦
    let w := c.val / (k + 1)
    let t := c.val % (k + 1)
    if hr : r.val < idList.length then
      if hw : w < idList.length then
        let rnts := activeRightNTs H Vals M₂ idList[w]
        if ht : t < rnts.length then
          decide (rnts[t] ∈ M₂ idList[r.val] idList[w])
        else false
      else false
    else false

/-- `O(k N^2)` decoder reconstructing `(M₁ ⊗ M₂)(I₁, I₂)` from `P_bool = M'_1 ⊗_Bool M'_2`
by probing at most `(k + 1)` left-driven pairs (`B₁ ∈ activeLeft` matched with its unique target
`B₂`) and `(k + 1)` right-driven pairs (`.eps` matched with `B₂ = .track i ∈ activeRight`),
performing at most `(2k + 2)` boolean-matrix lookups per `(I₁, I₂)` pair (`app_stack.tex:44-46`). -/
noncomputable def decodeStackBMM [DecidableEq Id] [DecidableEq P] [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) (Vals : Finset V)
    (M₁ M₂ : Finset (Operation Id P StackMethod (Option V) (StackRet V)) →
      Finset (Operation Id P StackMethod (Option V) (StackRet V)) → Finset (StackNT Vals))
    (P_bool : Fin (bmmDim H.procs.card (historyIdeals H).card) →
      Fin (bmmDim H.procs.card (historyIdeals H).card) → Bool)
    (I₁ I₂ : Finset (Operation Id P StackMethod (Option V) (StackRet V))) :
    Finset (StackNT Vals) :=
  let k := H.procs.card
  let N := (historyIdeals H).card
  let idList := (historyIdeals H).toList
  if I₁ ∈ historyIdeals H ∧ I₂ ∈ historyIdeals H then
    let u := idList.idxOf I₁
    let w := idList.idxOf I₂
    let lnts := activeLeftNTs H Vals M₁ I₁
    let rnts := activeRightNTs H Vals M₂ I₂
    let checkPair (s t : ℕ) : Bool :=
      if hr : u * (k + 1) + s < bmmDim k N then
        if hc : w * (k + 1) + t < bmmDim k N then
          P_bool ⟨u * (k + 1) + s, hr⟩ ⟨w * (k + 1) + t, hc⟩
        else false
      else false
    let fromLeft : Finset (StackNT Vals) :=
      (Finset.range (min (k + 1) lnts.length)).biUnion fun s ↦
        if hs : s < lnts.length then
          match lnts[s] with
          | .eps =>
            let t := rnts.idxOf .eps
            if t < min (k + 1) rnts.length ∧ checkPair s t then {.eps} else ∅
          | .pushNT i =>
            let t := rnts.idxOf (.track i)
            if t < min (k + 1) rnts.length ∧ checkPair s t then {.eps} else ∅
          | .peekNT i =>
            let t := rnts.idxOf (.track i)
            if t < min (k + 1) rnts.length ∧ checkPair s t then {.track i} else ∅
          | .track _ => ∅
        else ∅
    let fromRight : Finset (StackNT Vals) :=
      let sEps := lnts.idxOf .eps
      if sEps < min (k + 1) lnts.length then
        (Finset.range (min (k + 1) rnts.length)).biUnion fun t ↦
          if ht : t < rnts.length then
            match rnts[t] with
            | .track i => if checkPair sEps t then {.track i} else ∅
            | _ => ∅
          else ∅
      else ∅
    fromLeft ∪ fromRight
  else ∅

/-- Total decode lookups `(2k + 2) * N^2` added to `BMM(2kN + 2N)` (`app_stack_subcubic.tex:56`). -/
def stackMatMulViaBMMSteps (bmmSteps k N : ℕ) : ℕ :=
  bmmSteps + (2 * k + 2) * N ^ 2

/-- **Lemma A.3 / B.2 (`lem_A_3_mm_bmm_reduce`, `app_stack_subcubic.tex:55-57` &
`app_stack.tex:28-47`)**: for any well-formed stack history `H` (`N = |(historyIdeals H)|`,
`k = |H.procs|`), value set `Vals`, and sub-tables `M₁, M₂ ⊆ M⁺` of the Algorithm 2 recognition
table, multiplying the `(2kN + 2N) × (2kN + 2N)` boolean encodings `encodeStackLeft` and
`encodeStackRight` via `boolMatMul` and decoding via `decodeStackBMM` (at most `(2k + 2) * N^2`
lookups) reconstructs `cnfMatMul (frontierGraph H) (stackCNFGrammar Vals) M₁ M₂ I₁ I₂` on every pair
of ideals `I₁, I₂ ∈ historyIdeals H`. -/
theorem lem_A_3_mm_bmm_reduce
    [DecidableEq Id] [DecidableEq P] [DecidableEq V]
    {H : History Id P StackMethod (Option V) (StackRet V)} (hH : H.WellFormed)
    (Vals : Finset V)
    (M₁ M₂ : Finset (Operation Id P StackMethod (Option V) (StackRet V)) →
      Finset (Operation Id P StackMethod (Option V) (StackRet V)) → Finset (StackNT Vals))
    (hM₁ : ∀ U W, M₁ U W ⊆
      cykDagTable (frontierGraph H) (stackCNFGrammar Vals) Finset.card H.card U W)
    (hM₂ : ∀ U W, M₂ U W ⊆
      cykDagTable (frontierGraph H) (stackCNFGrammar Vals) Finset.card H.card U W)
    (bmmSteps : ℕ) :
    let P_bool := boolMatMul (encodeStackLeft H Vals M₁) (encodeStackRight H Vals M₂)
    (∀ I₁ ∈ historyIdeals H, ∀ I₂ ∈ historyIdeals H,
      decodeStackBMM H Vals M₁ M₂ P_bool I₁ I₂ =
        cnfMatMul (frontierGraph H) (stackCNFGrammar Vals) M₁ M₂ I₁ I₂) ∧
    stackMatMulViaBMMSteps bmmSteps H.procs.card (historyIdeals H).card =
      bmmSteps + (2 * H.procs.card + 2) * (historyIdeals H).card ^ 2 := by
  intro P_bool
  refine ⟨fun I₁ hI₁ I₂ hI₂ ↦ ?_, rfl⟩
  let k := H.procs.card
  let N := (historyIdeals H).card
  let idList := (historyIdeals H).toList
  have hid_len : idList.length = N := Finset.length_toList _
  have hu_lt : idList.idxOf I₁ < idList.length :=
    List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hI₁)
  have hw_lt : idList.idxOf I₂ < idList.length :=
    List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hI₂)
  have hu_get : idList[idList.idxOf I₁]'hu_lt = I₁ := List.getElem_idxOf hu_lt
  have hw_get : idList[idList.idxOf I₂]'hw_lt = I₂ := List.getElem_idxOf hw_lt
  let lnts := activeLeftNTs H Vals M₁ I₁
  let rnts := activeRightNTs H Vals M₂ I₂
  have hl_len : lnts.length ≤ k + 1 := by
    dsimp only [lnts, activeLeftNTs]
    rw [Finset.length_toList]
    have hb1 := (lem_B_1_tran_clo_card hH Vals hI₁).1
    refine (Finset.card_le_card ?_).trans hb1
    intro x hx
    obtain ⟨I₃, hI₃, hxf⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxM, hxl⟩ := Finset.mem_filter.mp hxf
    exact Finset.mem_biUnion.mpr ⟨I₃, hI₃, Finset.mem_filter.mpr ⟨hM₁ I₁ I₃ hxM, hxl⟩⟩
  have hr_len : rnts.length ≤ k + 1 := by
    dsimp only [rnts, activeRightNTs]
    rw [Finset.length_toList]
    have hb2 := (lem_B_1_tran_clo_card hH Vals hI₂).2
    refine (Finset.card_le_card ?_).trans hb2
    intro x hx
    obtain ⟨I₃, hI₃, hxf⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxM, hxr⟩ := Finset.mem_filter.mp hxf
    exact Finset.mem_biUnion.mpr ⟨I₃, hI₃, Finset.mem_filter.mpr ⟨hM₂ I₃ I₂ hxM, hxr⟩⟩
  have hl_mem : ∀ B₁, B₁ ∈ lnts ↔
      ∃ I₃ ∈ historyIdeals H, B₁ ∈ M₁ I₁ I₃ ∧ isLeftStackNT B₁ = true := by
    intro B₁
    dsimp only [lnts, activeLeftNTs]
    rw [Finset.mem_toList, Finset.mem_biUnion]
    simp only [Finset.mem_filter]
  have hr_mem : ∀ B₂, B₂ ∈ rnts ↔
      ∃ I₃ ∈ historyIdeals H, B₂ ∈ M₂ I₃ I₂ ∧ isRightStackNT B₂ = true := by
    intro B₂
    dsimp only [rnts, activeRightNTs]
    rw [Finset.mem_toList, Finset.mem_biUnion]
    simp only [Finset.mem_filter]
  have hP_iff : ∀ (s t : ℕ) (hs : s < lnts.length) (ht : t < rnts.length)
      (hrow : idList.idxOf I₁ * (k + 1) + s < bmmDim k N)
      (hcol : idList.idxOf I₂ * (k + 1) + t < bmmDim k N),
      P_bool ⟨idList.idxOf I₁ * (k + 1) + s, hrow⟩ ⟨idList.idxOf I₂ * (k + 1) + t, hcol⟩ = true ↔
        ∃ I₃ ∈ historyIdeals H, lnts[s] ∈ M₁ I₁ I₃ ∧ rnts[t] ∈ M₂ I₃ I₂ := by
    intro s t hs ht hrow hcol
    have hs_k : s < k + 1 := lt_of_lt_of_le hs hl_len
    have ht_k : t < k + 1 := lt_of_lt_of_le ht hr_len
    have hdiv_u : (idList.idxOf I₁ * (k + 1) + s) / (k + 1) = idList.idxOf I₁ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos k), Nat.div_eq_of_lt hs_k,
        Nat.zero_add]
    have hmod_s : (idList.idxOf I₁ * (k + 1) + s) % (k + 1) = s := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs_k]
    have hdiv_w : (idList.idxOf I₂ * (k + 1) + t) / (k + 1) = idList.idxOf I₂ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos k), Nat.div_eq_of_lt ht_k,
        Nat.zero_add]
    have hmod_t : (idList.idxOf I₂ * (k + 1) + t) % (k + 1) = t := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht_k]
    dsimp only [P_bool, boolMatMul]
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨midIdx, hL, hR⟩
      dsimp only [encodeStackLeft, encodeStackRight, k, N, idList, lnts, rnts] at hL hR
      dsimp only [k, N, idList, lnts, rnts] at hdiv_u hmod_s hdiv_w hmod_t hu_lt hw_lt
      dsimp only [k, N, idList, lnts, rnts] at hu_get hw_get hs ht
      simp only [hdiv_u, hmod_s, hu_lt, ↓reduceDIte, hu_get, hs] at hL
      by_cases hmid_lt : midIdx.val < (historyIdeals H).toList.length
      · simp only [hmid_lt, ↓reduceDIte, decide_eq_true_eq] at hL
        simp only [hdiv_w, hmod_t, hmid_lt, hw_lt, ↓reduceDIte, hw_get, ht,
          decide_eq_true_eq] at hR
        exact ⟨(historyIdeals H).toList[midIdx.val],
          Finset.mem_toList.mp (List.getElem_mem hmid_lt), hL, hR⟩
      · simp only [hmid_lt, ↓reduceDIte] at hL
        exact False.elim (Bool.false_ne_true hL)
    · rintro ⟨I₃, hI₃, hM₁_mem, hM₂_mem⟩
      have hmid_lt : idList.idxOf I₃ < idList.length :=
        List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hI₃)
      have hmid_get : idList[idList.idxOf I₃]'hmid_lt = I₃ := List.getElem_idxOf hmid_lt
      have hmid_dim : idList.idxOf I₃ < bmmDim k N := by
        rw [hid_len] at hmid_lt; dsimp only [bmmDim]; omega
      refine ⟨⟨idList.idxOf I₃, hmid_dim⟩, ?_, ?_⟩
      · dsimp only [encodeStackLeft, k, N, idList, lnts]
        dsimp only [k, N, idList, lnts] at hdiv_u hmod_s hu_lt hu_get hs hmid_lt
        dsimp only [k, N, idList, lnts] at hmid_get hM₁_mem
        simp only [hdiv_u, hmod_s, hu_lt, ↓reduceDIte, hu_get, hs, hmid_lt, hmid_get,
          decide_eq_true_eq]
        exact hM₁_mem
      · dsimp only [encodeStackRight, k, N, idList, rnts]
        dsimp only [k, N, idList, rnts] at hdiv_w hmod_t hw_lt hw_get ht hmid_lt
        dsimp only [k, N, idList, rnts] at hmid_get hM₂_mem
        simp only [hdiv_w, hmod_t, hmid_lt, hw_lt, ↓reduceDIte, hw_get, ht, hmid_get,
          decide_eq_true_eq]
        exact hM₂_mem
  have hrow_bound : ∀ s < k + 1, idList.idxOf I₁ * (k + 1) + s < bmmDim k N := by
    intro s hs
    have huN : idList.idxOf I₁ + 1 ≤ N := by rw [← hid_len]; exact hu_lt
    have hmul : (idList.idxOf I₁ + 1) * (k + 1) ≤ N * (k + 1) := Nat.mul_le_mul_right _ huN
    dsimp only [bmmDim]; nlinarith
  have hcol_bound : ∀ t < k + 1, idList.idxOf I₂ * (k + 1) + t < bmmDim k N := by
    intro t ht
    have hwN : idList.idxOf I₂ + 1 ≤ N := by rw [← hid_len]; exact hw_lt
    have hmul : (idList.idxOf I₂ + 1) * (k + 1) ≤ N * (k + 1) := Nat.mul_le_mul_right _ hwN
    dsimp only [bmmDim]; nlinarith
  have hmin_l : min (k + 1) lnts.length = lnts.length := Nat.min_eq_right hl_len
  have hmin_r : min (k + 1) rnts.length = rnts.length := Nat.min_eq_right hr_len
  dsimp only [k, N, idList, lnts, rnts] at hl_len hr_len hl_mem hr_mem hP_iff
  dsimp only [k, N, idList, lnts, rnts] at hrow_bound hcol_bound hmin_l hmin_r
  ext A
  rw [mem_cnfMatMul (C := stackCNFGrammar Vals)]
  simp only [frontierGraph_nodes]
  dsimp only [decodeStackBMM]
  have h12 : I₁ ∈ historyIdeals H ∧ I₂ ∈ historyIdeals H := ⟨hI₁, hI₂⟩
  simp only [h12, and_self, ↓reduceIte]
  rw [Finset.mem_union]
  simp only [hmin_l, hmin_r]
  constructor
  · rintro (hfl | hfr)
    · obtain ⟨s, hs_r, hmem_s⟩ := Finset.mem_biUnion.mp hfl
      have hs : s < (activeLeftNTs H Vals M₁ I₁).length := Finset.mem_range.mp hs_r
      simp only [hs, ↓reduceDIte] at hmem_s
      have hrow := hrow_bound s (lt_of_lt_of_le hs hl_len)
      cases hB₁ : (activeLeftNTs H Vals M₁ I₁)[s] with
      | track _ => simp [hB₁] at hmem_s
      | eps =>
        simp only [hB₁] at hmem_s
        by_cases ht : (activeRightNTs H Vals M₂ I₂).idxOf .eps <
            (activeRightNTs H Vals M₂ I₂).length
        · have hcol := hcol_bound _ (lt_of_lt_of_le ht hr_len)
          simp only [ht, hrow, hcol, ↓reduceDIte, true_and] at hmem_s
          by_cases hchk : P_bool ⟨(historyIdeals H).toList.idxOf I₁ * (H.procs.card + 1) + s, hrow⟩
              ⟨(historyIdeals H).toList.idxOf I₂ * (H.procs.card + 1) +
                (activeRightNTs H Vals M₂ I₂).idxOf .eps, hcol⟩ = true
          · simp only [hchk, ↓reduceIte, Finset.mem_singleton] at hmem_s
            subst hmem_s
            obtain ⟨I₃, hI₃, h1, h2⟩ := (hP_iff s _ hs ht hrow hcol).mp hchk
            rw [hB₁] at h1; rw [List.getElem_idxOf ht] at h2
            exact ⟨I₃, hI₃, .eps, h1, .eps, h2, mem_stackCNFGrammar_rules.mpr (Or.inl rfl)⟩
          · simp only [hchk] at hmem_s; exact absurd hmem_s (Finset.notMem_empty _)
        · simp only [ht, false_and, ↓reduceIte] at hmem_s
          exact absurd hmem_s (Finset.notMem_empty _)
      | pushNT i =>
        simp only [hB₁] at hmem_s
        by_cases ht : (activeRightNTs H Vals M₂ I₂).idxOf (.track i) <
            (activeRightNTs H Vals M₂ I₂).length
        · have hcol := hcol_bound _ (lt_of_lt_of_le ht hr_len)
          simp only [ht, hrow, hcol, ↓reduceDIte, true_and] at hmem_s
          by_cases hchk : P_bool ⟨(historyIdeals H).toList.idxOf I₁ * (H.procs.card + 1) + s, hrow⟩
              ⟨(historyIdeals H).toList.idxOf I₂ * (H.procs.card + 1) +
                (activeRightNTs H Vals M₂ I₂).idxOf (.track i), hcol⟩ = true
          · simp only [hchk, ↓reduceIte, Finset.mem_singleton] at hmem_s
            subst hmem_s
            obtain ⟨I₃, hI₃, h1, h2⟩ := (hP_iff s _ hs ht hrow hcol).mp hchk
            rw [hB₁] at h1; rw [List.getElem_idxOf ht] at h2
            exact ⟨I₃, hI₃, .pushNT i, h1, .track i, h2,
              mem_stackCNFGrammar_rules.mpr (Or.inr ⟨i, Or.inl rfl⟩)⟩
          · simp only [hchk] at hmem_s; exact absurd hmem_s (Finset.notMem_empty _)
        · simp only [ht, false_and, ↓reduceIte] at hmem_s
          exact absurd hmem_s (Finset.notMem_empty _)
      | peekNT i =>
        simp only [hB₁] at hmem_s
        by_cases ht : (activeRightNTs H Vals M₂ I₂).idxOf (.track i) <
            (activeRightNTs H Vals M₂ I₂).length
        · have hcol := hcol_bound _ (lt_of_lt_of_le ht hr_len)
          simp only [ht, hrow, hcol, ↓reduceDIte, true_and] at hmem_s
          by_cases hchk : P_bool ⟨(historyIdeals H).toList.idxOf I₁ * (H.procs.card + 1) + s, hrow⟩
              ⟨(historyIdeals H).toList.idxOf I₂ * (H.procs.card + 1) +
                (activeRightNTs H Vals M₂ I₂).idxOf (.track i), hcol⟩ = true
          · simp only [hchk, ↓reduceIte, Finset.mem_singleton] at hmem_s
            subst hmem_s
            obtain ⟨I₃, hI₃, h1, h2⟩ := (hP_iff s _ hs ht hrow hcol).mp hchk
            rw [hB₁] at h1; rw [List.getElem_idxOf ht] at h2
            exact ⟨I₃, hI₃, .peekNT i, h1, .track i, h2,
              mem_stackCNFGrammar_rules.mpr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)⟩
          · simp only [hchk] at hmem_s; exact absurd hmem_s (Finset.notMem_empty _)
        · simp only [ht, false_and, ↓reduceIte] at hmem_s
          exact absurd hmem_s (Finset.notMem_empty _)
    · by_cases hsEps : (activeLeftNTs H Vals M₁ I₁).idxOf .eps <
          (activeLeftNTs H Vals M₁ I₁).length
      · simp only [hsEps, ↓reduceIte] at hfr
        obtain ⟨t, ht_r, hmem_t⟩ := Finset.mem_biUnion.mp hfr
        have ht : t < (activeRightNTs H Vals M₂ I₂).length := Finset.mem_range.mp ht_r
        simp only [ht, ↓reduceDIte] at hmem_t
        cases hB₂ : (activeRightNTs H Vals M₂ I₂)[t] with
        | eps | pushNT _ | peekNT _ => simp [hB₂] at hmem_t
        | track i =>
          simp only [hB₂] at hmem_t
          have hrow := hrow_bound _ (lt_of_lt_of_le hsEps hl_len)
          have hcol := hcol_bound t (lt_of_lt_of_le ht hr_len)
          simp only [hrow, hcol, ↓reduceDIte] at hmem_t
          by_cases hchk : P_bool ⟨(historyIdeals H).toList.idxOf I₁ * (H.procs.card + 1) +
              (activeLeftNTs H Vals M₁ I₁).idxOf .eps, hrow⟩
            ⟨(historyIdeals H).toList.idxOf I₂ * (H.procs.card + 1) + t, hcol⟩ = true
          · simp only [hchk, ↓reduceIte, Finset.mem_singleton] at hmem_t
            subst hmem_t
            obtain ⟨I₃, hI₃, h1, h2⟩ := (hP_iff _ t hsEps ht hrow hcol).mp hchk
            rw [List.getElem_idxOf hsEps] at h1; rw [hB₂] at h2
            exact ⟨I₃, hI₃, .eps, h1, .track i, h2,
              mem_stackCNFGrammar_rules.mpr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)⟩
          · simp only [hchk] at hmem_t; exact absurd hmem_t (Finset.notMem_empty _)
      · simp only [hsEps, ↓reduceIte] at hfr
        exact absurd hfr (Finset.notMem_empty _)
  · rintro ⟨I₃, hI₃, B₁, hB₁, B₂, hB₂, hnode⟩
    obtain ⟨hlB₁, hrB₂⟩ := isLeft_and_isRight_of_mem_stackCNFGrammar_node hnode
    have hB₁_in : B₁ ∈ activeLeftNTs H Vals M₁ I₁ := (hl_mem B₁).mpr ⟨I₃, hI₃, hB₁, hlB₁⟩
    have hB₂_in : B₂ ∈ activeRightNTs H Vals M₂ I₂ := (hr_mem B₂).mpr ⟨I₃, hI₃, hB₂, hrB₂⟩
    have hs : (activeLeftNTs H Vals M₁ I₁).idxOf B₁ < (activeLeftNTs H Vals M₁ I₁).length :=
      List.idxOf_lt_length_of_mem hB₁_in
    have ht : (activeRightNTs H Vals M₂ I₂).idxOf B₂ < (activeRightNTs H Vals M₂ I₂).length :=
      List.idxOf_lt_length_of_mem hB₂_in
    have hrow := hrow_bound _ (lt_of_lt_of_le hs hl_len)
    have hcol := hcol_bound _ (lt_of_lt_of_le ht hr_len)
    have hP_true :
        P_bool ⟨(historyIdeals H).toList.idxOf I₁ * (H.procs.card + 1) +
            (activeLeftNTs H Vals M₁ I₁).idxOf B₁, hrow⟩
          ⟨(historyIdeals H).toList.idxOf I₂ * (H.procs.card + 1) +
            (activeRightNTs H Vals M₂ I₂).idxOf B₂, hcol⟩ = true := by
      rw [hP_iff _ _ hs ht hrow hcol, List.getElem_idxOf hs, List.getElem_idxOf ht]
      exact ⟨I₃, hI₃, hB₁, hB₂⟩
    rcases mem_stackCNFGrammar_rules.mp hnode with h0 | ⟨i, h1 | h2 | h3 | h4 | h5 | h6⟩
    · cases h0
      left
      refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr hs, ?_⟩
      have hget : (activeLeftNTs H Vals M₁ I₁)[(activeLeftNTs H Vals M₁ I₁).idxOf .eps]'hs = .eps :=
        List.getElem_idxOf hs
      simp only [hs, ↓reduceDIte, hget, ht, hrow, hcol, hP_true, and_self, ↓reduceIte,
        Finset.mem_singleton]
    · cases h1
      left
      refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr hs, ?_⟩
      have hget :
          (activeLeftNTs H Vals M₁ I₁)[(activeLeftNTs H Vals M₁ I₁).idxOf (.pushNT i)]'hs =
            .pushNT i := List.getElem_idxOf hs
      simp only [hs, ↓reduceDIte, hget, ht, hrow, hcol, hP_true, and_self, ↓reduceIte,
        Finset.mem_singleton]
    · cases h2
      left
      refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr hs, ?_⟩
      have hget :
          (activeLeftNTs H Vals M₁ I₁)[(activeLeftNTs H Vals M₁ I₁).idxOf (.peekNT i)]'hs =
            .peekNT i := List.getElem_idxOf hs
      simp only [hs, ↓reduceDIte, hget, ht, hrow, hcol, hP_true, and_self, ↓reduceIte,
        Finset.mem_singleton]
    · cases h3
      right
      simp only [hs, ↓reduceIte]
      refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr ht, ?_⟩
      have hget :
          (activeRightNTs H Vals M₂ I₂)[(activeRightNTs H Vals M₂ I₂).idxOf (.track i)]'ht =
            .track i := List.getElem_idxOf ht
      simp only [ht, ↓reduceDIte, hget, hrow, hcol, hP_true, ↓reduceIte, Finset.mem_singleton]
    · cases h4
    · cases h5
    · cases h6

end TransitiveClosureAndBMMReduction

end Papers.arxiv_2509_05586

