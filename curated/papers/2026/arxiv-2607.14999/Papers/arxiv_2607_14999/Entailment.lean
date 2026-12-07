module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Dijkstra, Benedikt Ahrens,
   "Verification of a DPLL Transition System in Rocq", arXiv:2607.14999,
   https://arxiv.org/abs/2607.14999. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14999.Termination

/-!
# Entailment and Unsatisfiability Reflection

This module formalizes the entailment development and unsatisfiability reflection theorem from
Section 3.2 (`main.tex:730-793`) of "Verification of a DPLL Transition System in Rocq"
(`arXiv:2607.14999`).

## Main definitions

* `Papers.arxiv_2607_14999.ModelPreserving`: model-preserving literals (`main.tex:731-733`).
* `Papers.arxiv_2607_14999.LocallyModelPreserving`: locally model-preserving literals
  (`main.tex:731-733`).
* `Papers.arxiv_2607_14999.Entails` (`def:entails`, `main.tex:735-743`): inductive entailment
  relation accounting for both decision literals and pure (model-preserving) literals.

## Main results

* `Papers.arxiv_2607_14999.entailment` (`lem:entailment`, `main.tex:747-750`): if `m` has no
  decisions, `m'` is a model of `f`, and `f` entails `m`, then `m' m` is also a model of `f`.
* `Papers.arxiv_2607_14999.trans_entails` (`main.tex:761-764`): transitions preserve entailment.
* `Papers.arxiv_2607_14999.derivation_entails` (`lemma:derivation_entails`, `main.tex:766-770`):
  derivations preserve entailment.
* `Papers.arxiv_2607_14999.final_unsat_refl` (`theorem:final_unsat_refl`, `main.tex:780-785`):
  there exists a derivation from `∅ ∥ f` to `fail` if and only if `f` is unsatisfiable.
-/

public section

namespace Papers.arxiv_2607_14999

open Cslib.Logic.PL
open Cslib.Algorithms.Lean.CDCL

/-! ### Model-preserving literals and entailment (`main.tex:730-743`) -/

/-- A literal `l` is model-preserving in `f` if extending any model `m'` of `f` by `l` yields a
model `m' l` of `f` (`main.tex:731-733`). -/
def ModelPreserving (f : CNF) (l : Lit) : Prop :=
  ∀ m' : PA, Model m' f → Model (addProp m' l) f

/-- A literal `l` is locally model-preserving in `f` relative to `m` if extending any model `m'`
of `f` satisfying `m` by `l` yields a model `m' l` of `f` (`main.tex:731-733`). -/
def LocallyModelPreserving (f : CNF) (m : PA) (l : Lit) : Prop :=
  ∀ m' : PA, SatPA m' m → Model m' f → Model (addProp m' l) f

/-- Every model-preserving literal in `f` is locally model-preserving relative to any partial
assignment `m`. -/
theorem modelPreserving_imp_locallyModelPreserving {f : CNF} {l : Lit}
    (h : ModelPreserving f l) (m : PA) : LocallyModelPreserving f m l :=
  fun m' _ hmod ↦ h m' hmod

/-- Entailment of a partial assignment `m` by a formula `f` (`def:entails`, `main.tex:735-743`).
1. `base`: every model of `f` satisfies `m`, and `m` contains no decision literals.
2. `dec`: `m = m' lᵈ n` where every model of `f` satisfying `m' lᵈ` satisfies `n`, `n` has no
   decisions, and `f` entails `m'`.
3. `pure`: `m = m' l n` where `l` is model-preserving in `f`, every model of `f` satisfying `m' l`
   satisfies `n`, `n` has no decisions, and `f` entails `m'`. -/
inductive Entails (f : CNF) : PA → Prop
  /-- Case 1: every model of `f` satisfies `m`, and `m` contains no decision literals. -/
  | base {m : PA} (hmod : ∀ M : PA, Model M f → SatPA M m) (hnd : NoDecisions m) :
      Entails f m
  /-- Case 2: decision split `m' lᵈ n` with decision-free tail `n` entailed by `f` and `m' lᵈ`. -/
  | dec {m' n : PA} {l : Lit}
      (hmod : ∀ M : PA, Model M f → SatPA M (addDec m' l) → SatPA M n)
      (hnd : NoDecisions n) (hent : Entails f m') :
      Entails f (extendPA (addDec m' l) n)
  /-- Case 3: model-preserving literal split `m' l n` with decision-free tail `n` entailed by `f`
  and `m' l`. -/
  | pure {m' n : PA} {l : Lit}
      (hmp : ModelPreserving f l)
      (hmod : ∀ M : PA, Model M f → SatPA M (addProp m' l) → SatPA M n)
      (hnd : NoDecisions n) (hent : Entails f m') :
      Entails f (extendPA (addProp m' l) n)

/-- Every formula entails the empty partial assignment. -/
theorem entails_nil (f : CNF) : Entails f [] :=
  Entails.base (fun M _ ↦ satPA_nil M) noDecisions_nil

/-! ### Lemma `entailment` (`lem:entailment`, `main.tex:747-750`) -/

/-- **Lemma `entailment`** (`lem:entailment`, `main.tex:747-750`): if `m` contains no decisions,
`m'` is a model of `f`, and `f` entails `m`, then `m' m` (`extendPA m' m`) is also a model of
`f`. -/
theorem entailment {m m' : PA} {f : CNF} (hnd : NoDecisions m) (hmod : Model m' f)
    (hent : Entails f m) : Model (extendPA m' m) f := by
  induction hent with
  | @base m₀ hall _ =>
    exact model_extendPA_of_satPA hmod (hall m' hmod)
  | @dec m₁ n l _ _ _ _ =>
    have hfalse : ({ lit := l, decision := true } : Entry).decision = false :=
      (noDecisions_iff _).1 hnd ⟨l, true⟩ (List.mem_append_right n List.mem_cons_self)
    cases hfalse
  | @pure m₁ n l hmp hall _ _ ih =>
    have hsplit : NoDecisions m₁ := by
      have h1 : NoDecisions (addProp m₁ l) := (noDecisions_extendPA_iff.1 hnd).1
      exact (noDecisions_cons_iff.1 h1).2
    have hm₁ : Model (extendPA m' m₁) f := ih hsplit
    have hml : Model (addProp (extendPA m' m₁) l) f := hmp (extendPA m' m₁) hm₁
    have hsat_ml : SatPA (addProp (extendPA m' m₁) l) (addProp m₁ l) := by
      change SatPA (extendPA m' (addProp m₁ l)) (addProp m₁ l)
      exact satPA_extendPA_right m' (addProp m₁ l)
    have hsat_n : SatPA (addProp (extendPA m' m₁) l) n := hall _ hml hsat_ml
    have hfin : Model (extendPA (addProp (extendPA m' m₁) l) n) f :=
      model_extendPA_of_satPA hml hsat_n
    rwa [← extendPA_addProp_right, extendPA_assoc] at hfin

/-! ### Helper lemmas for transition preservation of entailment -/

private theorem modelPreserving_of_pure {f : CNF} {l : Lit}
    (hpure : ¬ OccursInFormula (neg l) f) : ModelPreserving f l := by
  intro m' hmod
  rw [model_iff] at hmod ⊢
  intro c hc
  obtain ⟨k, hk, hT⟩ := hmod c hc
  refine ⟨k, hk, ?_⟩
  by_cases hv : l.1 = k.1
  · rcases (fst_eq_iff_eq_or_eq_neg l k).1 hv with rfl | hneg
    · exact lEval_cons_self m' l false
    · have hkn : k = neg l := by rw [hneg, neg_neg]
      exact (hpure ((occursInFormula_iff (neg l) f).2 ⟨c, hc, hkn ▸ hk⟩)).elim
  · rw [lEval_addProp_of_var_ne hv]
    exact hT

private theorem satPA_addProp_of_lEval {M m : PA} {l : Lit}
    (hsat : SatPA M m) (hl : lEval M l = .T) : SatPA M (addProp m l) := by
  rw [satPA_iff] at hsat ⊢
  intro k hk
  by_cases hv : l.1 = k.1
  · rcases (fst_eq_iff_eq_or_eq_neg l k).1 hv with rfl | hneg
    · exact hl
    · have hkn : k = neg l := by rw [hneg, neg_neg]
      subst hkn
      rw [lEval_addProp_self_neg] at hk
      cases hk
  · rw [lEval_addProp_of_var_ne hv] at hk
    exact hsat k hk

private theorem entails_addProp_of_entails {f : CNF} {m : PA} {l : Lit}
    (hent : Entails f m) (himp : ∀ M : PA, Model M f → SatPA M m → lEval M l = .T) :
    Entails f (addProp m l) := by
  cases hent with
  | @base m₀ hmod hnd =>
    refine Entails.base (fun M hM ↦ satPA_addProp_of_lEval (hmod M hM) (himp M hM (hmod M hM))) ?_
    exact noDecisions_cons_iff.2 ⟨rfl, hnd⟩
  | @dec m₁ n d hmod hnd hent' =>
    rw [← extendPA_addProp_right]
    refine Entails.dec (fun M hM hsat ↦ ?_) (noDecisions_cons_iff.2 ⟨rfl, hnd⟩) hent'
    have hsat_n : SatPA M n := hmod M hM hsat
    have hsat_all : SatPA M (extendPA (addDec m₁ d) n) := satPA_extendPA hsat hsat_n
    exact satPA_addProp_of_lEval hsat_n (himp M hM hsat_all)
  | @pure m₁ n p hmp hmod hnd hent' =>
    rw [← extendPA_addProp_right]
    refine Entails.pure hmp (fun M hM hsat ↦ ?_) (noDecisions_cons_iff.2 ⟨rfl, hnd⟩) hent'
    have hsat_n : SatPA M n := hmod M hM hsat
    have hsat_all : SatPA M (extendPA (addProp m₁ p) n) := satPA_extendPA hsat hsat_n
    exact satPA_addProp_of_lEval hsat_n (himp M hM hsat_all)

private theorem split_last_decision_unique {m₁ m₂ n₁ n₂ : PA} {l₁ l₂ : Lit}
    (hnd₁ : NoDecisions n₁) (hnd₂ : NoDecisions n₂)
    (heq : extendPA (addDec m₁ l₁) n₁ = extendPA (addDec m₂ l₂) n₂) :
    m₁ = m₂ ∧ l₁ = l₂ ∧ n₁ = n₂ := by
  induction n₁ generalizing n₂ with
  | nil =>
    cases n₂ with
    | nil =>
      rw [extendPA_nil_right, extendPA_nil_right] at heq
      obtain ⟨hl, hm⟩ := addDec_injective_left heq
      exact ⟨hm, hl, rfl⟩
    | cons e₂ r₂ =>
      rw [extendPA_nil_right, extendPA_cons_right] at heq
      exact (addDec_ne_cons_of_decision_false (noDecisions_cons_iff.1 hnd₂).1 heq).elim
  | cons e₁ r₁ ih =>
    cases n₂ with
    | nil =>
      rw [extendPA_cons_right, extendPA_nil_right] at heq
      exact (addDec_ne_cons_of_decision_false (noDecisions_cons_iff.1 hnd₁).1 heq.symm).elim
    | cons e₂ r₂ =>
      rw [extendPA_cons_right, extendPA_cons_right, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      obtain ⟨hm, hl, hr⟩ :=
        ih (noDecisions_cons_iff.1 hnd₁).2 (noDecisions_cons_iff.1 hnd₂).2 htail
      exact ⟨hm, hl, congrArg (e₁ :: ·) hr⟩

private theorem split_decision_in_prop_prefix {m₁ m₂ n₁ n₂ : PA} {l₁ p : Lit}
    (hnd₁ : NoDecisions n₁) (hnd₂ : NoDecisions n₂)
    (heq : extendPA (addDec m₁ l₁) n₁ = extendPA (addProp m₂ p) n₂) :
    ∃ n₀ : PA, NoDecisions n₀ ∧ m₂ = extendPA (addDec m₁ l₁) n₀ := by
  induction n₂ generalizing n₁ with
  | nil =>
    cases n₁ with
    | nil =>
      rw [extendPA_nil_right, extendPA_nil_right] at heq
      exact (addDec_ne_addProp m₁ m₂ l₁ p heq).elim
    | cons e₁ r₁ =>
      rw [extendPA_cons_right, extendPA_nil_right, addProp_eq_cons, List.cons.injEq] at heq
      exact ⟨r₁, (noDecisions_cons_iff.1 hnd₁).2, heq.2.symm⟩
  | cons e₂ r₂ ih =>
    cases n₁ with
    | nil =>
      rw [extendPA_nil_right, extendPA_cons_right] at heq
      exact (addDec_ne_cons_of_decision_false (noDecisions_cons_iff.1 hnd₂).1 heq).elim
    | cons e₁ r₁ =>
      rw [extendPA_cons_right, extendPA_cons_right, List.cons.injEq] at heq
      exact ih (noDecisions_cons_iff.1 hnd₁).2 (noDecisions_cons_iff.1 hnd₂).2 heq.2

private theorem entails_backtrack_aux {f : CNF} {m : PA} (hent : Entails f m) :
    ∀ {m₁ n : PA} {l : Lit},
      m = extendPA (addDec m₁ l) n → NoDecisions n →
      (∀ M : PA, Model M f → ¬ SatPA M m) →
      Entails f (addProp m₁ (neg l)) := by
  induction hent with
  | @base m₀ _ hnd =>
    intro m₁ n l heq _ _
    subst heq
    have hfalse : ({ lit := l, decision := true } : Entry).decision = false :=
      (noDecisions_iff _).1 hnd ⟨l, true⟩ (List.mem_append_right n List.mem_cons_self)
    cases hfalse
  | @dec m' n' d hmod hnd' hent' _ =>
    intro m₁ n l heq hnd hunsat
    obtain ⟨rfl, rfl, rfl⟩ := split_last_decision_unique hnd' hnd heq
    refine entails_addProp_of_entails hent' fun M hM hsat ↦ ?_
    rw [lEval_neg_eq_T_iff]
    cases hl : lEval M d with
    | F => rfl
    | T =>
      have hsat_dec : SatPA M (addDec m' d) := by
        rw [satPA_iff]
        intro k hk
        by_cases hv : d.1 = k.1
        · rcases (fst_eq_iff_eq_or_eq_neg d k).1 hv with rfl | hneg
          · exact hl
          · have hkn : k = neg d := by rw [hneg, neg_neg]
            subst hkn
            rw [lEval_addDec_self_neg] at hk
            cases hk
        · rw [lEval_addDec_of_var_ne hv] at hk
          exact (satPA_iff M m').1 hsat k hk
      exact (hunsat M hM (satPA_extendPA hsat_dec (hmod M hM hsat_dec))).elim
    | U =>
      have hM' : Model (addProp M d) f := model_cons_of_lEval_eq_U hM hl
      have hsat_dec : SatPA (addProp M d) (addDec m' d) := satPA_cons_cons hsat d false true
      exact (hunsat (addProp M d) hM' (satPA_extendPA hsat_dec (hmod _ hM' hsat_dec))).elim
  | @pure m' n' p hmp hmod hnd' hent' ih =>
    intro m₁ n l heq hnd hunsat
    obtain ⟨n₀, hn₀, hm'⟩ := split_decision_in_prop_prefix hnd hnd' heq.symm
    refine ih hm' hn₀ fun M hM hsat ↦ ?_
    have hMp : Model (addProp M p) f := hmp M hM
    have hsat_p : SatPA (addProp M p) (addProp m' p) := satPA_cons_cons hsat p false false
    have hsat_all : SatPA (addProp M p) (extendPA (addProp m' p) n') :=
      satPA_extendPA hsat_p (hmod _ hMp hsat_p)
    exact hunsat (addProp M p) hMp hsat_all

private theorem not_satPA_of_false_clause {M m : PA} {f : CNF} {c : Clause}
    (hM : Model M f) (hc : c ∈ f) (hfalse : cEval m c = .F) : ¬ SatPA M m := by
  intro hsat
  obtain ⟨l, hl, hT⟩ := (model_iff M f).1 hM c hc
  have hF : lEval m l = .F := (cEval_eq_F_iff m c).1 hfalse l hl
  have hnegT : lEval M (neg l) = .T :=
    (satPA_iff M m).1 hsat (neg l) ((lEval_neg_eq_T_iff m l).2 hF)
  have hMF : lEval M l = .F := (lEval_neg_eq_T_iff M l).1 hnegT
  rw [hT] at hMF
  cases hMF

/-! ### Entailment preservation and Theorem `final_unsat_refl` (`main.tex:761-785`) -/

/-- **Lemma `trans_entails`** (`main.tex:761-764`): if there is a transition from `m ∥ f` to
`m' ∥ f` and `f` entails `m`, then `f` entails `m'`. -/
theorem trans_entails {m m' : PA} {f : CNF}
    (ht : Trans (.state m f) (.state m' f)) (hent : Entails f m) : Entails f m' := by
  generalize hs₁ : State.state m f = s₁ at ht
  generalize hs₂ : State.state m' f = s₂ at ht
  cases ht with
  | @unitPropagate _ _ c l hc hl hfalse _ =>
    cases hs₁
    cases hs₂
    refine entails_addProp_of_entails hent fun M hM hsat ↦ ?_
    obtain ⟨k, hk, hT⟩ := (model_iff M f).1 hM c hc
    by_cases hkl : k = l
    · exact hkl ▸ hT
    · have hF : lEval m k = .F := hfalse k hk hkl
      have hnegT : lEval M (neg k) = .T :=
        (satPA_iff M m).1 hsat (neg k) ((lEval_neg_eq_T_iff m k).2 hF)
      have hMF : lEval M k = .F := (lEval_neg_eq_T_iff M k).1 hnegT
      rw [hT] at hMF
      cases hMF
  | decide _ _ =>
    cases hs₁
    cases hs₂
    exact Entails.dec (fun M _ _ ↦ satPA_nil M) noDecisions_nil hent
  | fail _ _ _ =>
    cases hs₂
  | @backtrack m₁ n _ c l hc hfalse hnodec =>
    cases hs₁
    cases hs₂
    exact entails_backtrack_aux hent rfl hnodec fun M hM ↦
      not_satPA_of_false_clause hM hc hfalse
  | @pure _ _ l _ hpure _ =>
    cases hs₁
    cases hs₂
    exact Entails.pure (modelPreserving_of_pure hpure) (fun M _ _ ↦ satPA_nil M)
      noDecisions_nil hent

/-- **Lemma `derivation_entails`** (`lemma:derivation_entails`, `main.tex:766-770`): if there is
a derivation from `m ∥ f` to `m' ∥ f` and `f` entails `m`, then `f` entails `m'`. -/
theorem derivation_entails {m m' : PA} {f : CNF}
    (hd : Derivation (.state m f) (.state m' f)) (hent : Entails f m) : Entails f m' := by
  generalize hs₁ : State.state m f = s₁ at hd
  generalize hs₂ : State.state m' f = s₂ at hd
  induction hd generalizing m' with
  | refl =>
    rw [← hs₁] at hs₂
    cases hs₂
    exact hent
  | @tail b _ hrest hstep ih =>
    subst hs₂
    cases b with
    | fail => exact (trans_fail_false _ hstep).elim
    | state m₁ f₁ =>
      have hf₁ : f₁ = f := derivation_preserves_cnf (hs₁ ▸ hrest)
      subst hf₁
      exact trans_entails hstep (ih rfl)

/-- **Theorem `final_unsat_refl`** (`theorem:final_unsat_refl`, `main.tex:780-785`): there exists
a derivation from the initial state `∅ ∥ f` to `fail` if and only if `f` is unsatisfiable. -/
theorem final_unsat_refl (f : CNF) : Derivation (initState f) .fail ↔ Unsat f := by
  rw [unsat_iff, sat_iff]
  constructor
  · intro hfail ⟨m₀, hm₀⟩
    obtain ⟨m', hderiv, hstep⟩ := fail_predecessor hfail
    have hent : Entails f m' := derivation_entails hderiv (entails_nil f)
    generalize hs₁ : State.state m' f = s₁ at hstep
    generalize hs₂ : State.fail = s₂ at hstep
    cases hstep with
    | fail hc hfalse hnodec =>
      cases hs₁
      have hmod : Model (extendPA m₀ m') f := entailment hnodec hm₀ hent
      exact not_satPA_of_false_clause hmod hc hfalse (satPA_extendPA_right m₀ m')
    | unitPropagate _ _ _ _ => cases hs₂
    | decide _ _ => cases hs₂
    | backtrack _ _ _ => cases hs₂
    | pure _ _ _ => cases hs₂
  · intro hunsat
    obtain ⟨s, hderiv, hfin⟩ := wf_trans.to_normalizing (initState f)
    cases s with
    | fail => exact hderiv
    | state m f' =>
      have hf' : f' = f := derivation_preserves_cnf hderiv
      subst hf'
      exact (hunsat ⟨m, final_model hfin⟩).elim

end Papers.arxiv_2607_14999
