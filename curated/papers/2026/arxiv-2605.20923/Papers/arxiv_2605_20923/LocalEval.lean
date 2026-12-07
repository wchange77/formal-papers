module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Bollig, "Causal Past Logic for
   Runtime Verification of Distributed LLM Agent Workflows", arXiv:2605.20923,
   https://arxiv.org/abs/2605.20923. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20923.MSC
public import Papers.arxiv_2605_20923.CPLSyntax
public import Papers.arxiv_2605_20923.CPLSemantics
public import Papers.arxiv_2605_20923.MonitorState

/-!
# Coherent Pre-Evaluation States and Local Evaluation Correctness

This module formalizes Definition 5 (`def:coherent-pre-evaluation`, `main.tex:774-818`)
and Lemma 1 (`lem:local-evaluation`, `main.tex:820-875`) of Benedikt Bollig, *Causal Past
Logic for Runtime Verification of Distributed LLM Agent Workflows* (`arXiv:2605.20923`).

## Main definitions

* `Papers.arxiv_2605_20923.CoherentPreEval` — Definition 5 (`main.tex:774-818`), the
  four-part coherence condition for a lifeline's monitor state immediately prior to
  evaluating monitored subformulas at event `e ∈ E_A`.

## Main results

* `Papers.arxiv_2605_20923.local_evaluation` — Lemma 1 (`lem:local-evaluation`,
  `main.tex:820-830`): whenever the pre-evaluation state of lifeline `A` is coherent at
  `e ∈ E_A`, Algorithm 2 (`evalFormula`) agrees with denotational CPL satisfaction
  `M, e ⊨ ψ` for every `ψ ∈ sub(Φ)`.
-/

public section

namespace Papers.arxiv_2605_20923

universe u v w z p

variable {L : Type u} {E : Type v} {Var : Type w} {Val : Type z} {Pred : Type p}

/-- **Definition 5 (Coherent pre-evaluation state, `main.tex:774-818`)**.
For `e ∈ E_A`, the monitor state `st` of lifeline `A` is *coherent before evaluating
formulas at `e`* when:
(i) `st.vc B = |{f ∈ E_B | f ≤_M e}|` for every lifeline `B`;
(ii) for every `B ≠ A`, entries for `B` are absent when `st.vc B = 0` and describe `e^B_k`
     when `st.vc B = k > 0`;
(iii) for `A`, `st.store` matches `val(e)` on monitored unqualified variables and
      `st.var A` matches `val(e)` on `Vars(Φ)`;
(iv) for every `ψ ∈ sub(Φ)`, `st.old ψ` gives the truth value of `ψ` at `last_loc(e)` if it
     exists, and `false` otherwise. -/
structure CoherentPreEval [Fintype E] [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool) (A : L) (e : E)
    (st : MonitorState L Var Pred Val) : Prop where
  /-- Condition (i): `vc_A(B) = |{f ∈ E_B | f ≤_M e}|` for every lifeline `B`. -/
  vc_eq : ∀ B : L, st.vc B = (M.causalPastOn B e).card
  /-- Condition (ii)(a): for `B ≠ A` with `vc_A(B) = 0`, all `B`-entries are absent. -/
  remote_absent : ∀ B : L, B ≠ A → st.vc B = 0 →
    (∀ ψ ∈ sub Φ, st.view B ψ = none) ∧ (∀ x ∈ crossVars Φ, st.var B x = none)
  /-- Condition (ii)(b): for `B ≠ A` with `vc_A(B) = k > 0`, `B`-entries describe `e^B_k`. -/
  remote_defined : ∀ B : L, B ≠ A → ∀ f : E, M.nthEvent B (st.vc B) = some f →
    (∀ ψ ∈ sub Φ, ∃ b : Bool, st.view B ψ = some b ∧ (b = true ↔ M.Satisfies interp f ψ)) ∧
    (∀ x ∈ crossVars Φ, st.var B x = some (M.val f x))
  /-- Condition (iii)(a): `σ_A(x) = val(e)(x)` for every monitored unqualified variable `x`. -/
  store_eq : ∀ x ∈ localVars Φ, st.store x = M.val e x
  /-- Condition (iii)(b): `var_A(A, x) = some (val(e)(x))` for every `x ∈ Vars(Φ)`. -/
  local_var_eq : ∀ x ∈ crossVars Φ, st.var A x = some (M.val e x)
  /-- Condition (iv): `old_A(ψ)` is the truth value of `ψ` at `last_loc(e)`, or `false` if
  no previous local event exists. -/
  old_eq : ∀ ψ ∈ sub Φ,
    match M.lastLocal e with
    | some ePrev => st.old ψ = true ↔ M.Satisfies interp ePrev ψ
    | none => st.old ψ = false

/-- Helper: under coherence at `e ∈ E_A`, the previous-local guard `(vc_A(A) > 1) && old_A(θ)`
matches `M, e ⊨ Y θ` for every `θ ∈ sub(Φ)`. -/
private theorem eval_prev_iff_of_coherent
    [Fintype E] [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    {M : MSC L E Var Val} {Φ : Finset (Formula L Var Pred)}
    {interp : Pred → List Val → Bool}
    {A : L} {e : E} (he : M.pid e = A)
    {st : MonitorState L Var Pred Val}
    (hcoh : CoherentPreEval M Φ interp A e st)
    {θ : Formula L Var Pred} (hθ : θ ∈ sub Φ) :
    (decide (st.vc A > 1) && st.old θ) = true ↔ M.Satisfies interp e (.prev θ) := by
  have hvcA : st.vc A = M.localIndex e := by
    rw [hcoh.vc_eq A, ← he, M.card_causalPastOn_self]
  have hold := hcoh.old_eq θ hθ
  rw [M.satisfies_prev_iff]
  cases hlast : M.lastLocal e with
  | none =>
    rw [hlast] at hold
    have hidx1 : M.localIndex e = 1 := M.localIndex_eq_one_iff_lastLocal_none.mpr hlast
    simp [hvcA, hidx1, hold]
  | some ePrev =>
    rw [hlast] at hold
    have hgt1 : 1 < M.localIndex e :=
      M.one_lt_localIndex_iff_lastLocal_isSome.mpr (by simp [hlast])
    have hdec : decide (st.vc A > 1) = true := by
      rw [hvcA]
      exact decide_eq_true hgt1
    simp only [hdec, Bool.true_and, hold]
    constructor
    · intro hsat
      exact ⟨ePrev, rfl, hsat⟩
    · rintro ⟨f, hf, hsat⟩
      cases hf
      exact hsat

/-- **Lemma 1 (Local evaluation, `lem:local-evaluation`, `main.tex:820-875`)**.
Let `e ∈ E_A`. If the monitor state `st` of lifeline `A` is coherent before evaluating
formulas at `e`, then for every monitored subformula `ψ ∈ sub(Φ)`,
`evalFormula interp A st ψ = true ↔ M.Satisfies interp e ψ`. -/
theorem local_evaluation
    [Fintype E] [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]
    (M : MSC L E Var Val) (Φ : Finset (Formula L Var Pred))
    (interp : Pred → List Val → Bool)
    {A : L} {e : E} (he : M.pid e = A)
    {st : MonitorState L Var Pred Val}
    (hcoh : CoherentPreEval M Φ interp A e st)
    {ψ : Formula L Var Pred} (hψ : ψ ∈ sub Φ) :
    evalFormula interp A st ψ = true ↔ M.Satisfies interp e ψ := by
  induction ψ with
  | atom α =>
    -- Atomic condition `α`: runtime term values match denotational term values on `α.args`.
    rw [evalFormula_atom, M.satisfies_atom_iff]
    suffices hterm : ∀ t ∈ α.args, runtimeEvalTerm st.store st.var t = M.evalTerm e t by
      rw [evalAtom_congr interp hterm]
    intro t ht
    cases t with
    | localVar x =>
      have hx : x ∈ localVars Φ := mem_localVars_of_atom hψ ht
      simp only [runtimeEvalTerm_localVar, MSC.evalTerm_localVar, hcoh.store_eq x hx]
    | atField B x =>
      have hx : x ∈ crossVars Φ := mem_crossVars_of_atom hψ ht
      simp only [runtimeEvalTerm_atField, MSC.evalTerm_atField]
      by_cases hBA : B = A
      · subst hBA
        rw [M.lastVisible_self he, Option.map_some, hcoh.local_var_eq x hx]
      · rw [M.lastVisible_eq_nthEvent, ← hcoh.vc_eq B]
        by_cases h0 : st.vc B = 0
        · rw [h0, M.nthEvent_zero, Option.map_none]
          exact (hcoh.remote_absent B hBA h0).2 x hx
        · have hpos : 0 < (M.causalPastOn B e).card := by
            rw [← hcoh.vc_eq B]
            exact Nat.pos_of_ne_zero h0
          obtain ⟨f, hf, _⟩ := M.exists_nthEvent_of_causalPastOn_pos hpos
          rw [← hcoh.vc_eq B] at hf
          rw [hf, Option.map_some]
          exact (hcoh.remote_defined B hBA f hf).2 x hx
  | prev θ ih =>
    -- Previous modality `Y θ`: handled directly by coherence condition (iv) and `vc_A(A) > 1`.
    rw [evalFormula_prev]
    exact eval_prev_iff_of_coherent he hcoh (mem_sub_of_prev hψ)
  | atLifeline B θ ih =>
    -- Causal modality `@B(θ)`: self-lifeline recurses; remote lifeline reads `view_A(B, θ)`.
    rw [evalFormula_atLifeline]
    have hθ : θ ∈ sub Φ := mem_sub_of_atLifeline hψ
    by_cases hBA : B = A
    · subst hBA
      simp only [↓reduceIte]
      rw [ih hθ, M.satisfies_atLifeline_self interp he θ]
    · simp only [hBA, ↓reduceIte]
      rw [M.satisfies_atLifeline_iff, M.lastVisible_eq_nthEvent, ← hcoh.vc_eq B]
      by_cases h0 : st.vc B = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hpos : 0 < (M.causalPastOn B e).card := by
          rw [← hcoh.vc_eq B]
          exact Nat.pos_of_ne_zero h0
        obtain ⟨f, hf, _⟩ := M.exists_nthEvent_of_causalPastOn_pos hpos
        rw [← hcoh.vc_eq B] at hf
        obtain ⟨b, hview, hiff⟩ := (hcoh.remote_defined B hBA f hf).1 θ hθ
        rw [hview, Option.getD_some, hf]
        constructor
        · intro hb
          exact ⟨f, rfl, hiff.mp hb⟩
        · rintro ⟨f', hf', hsat⟩
          cases hf'
          exact hiff.mpr hsat
  | since θ₁ θ₂ ih₁ ih₂ =>
    -- Past-time since `θ₁ S θ₂`: uses the local recurrence `θ₂ ∨ (θ₁ ∧ Y(θ₁ S θ₂))`.
    rw [evalFormula_since, M.satisfies_since_iff]
    have h₁ : θ₁ ∈ sub Φ := mem_sub_of_since_left hψ
    have h₂ : θ₂ ∈ sub Φ := mem_sub_of_since_right hψ
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    rw [ih₂ h₂, ih₁ h₁, ← Bool.and_eq_true, eval_prev_iff_of_coherent he hcoh hψ]
  | not θ ih =>
    rw [evalFormula_not, M.satisfies_not_iff, Bool.not_eq_true', Bool.eq_false_iff]
    exact not_congr (ih (mem_sub_of_not hψ))
  | and θ₁ θ₂ ih₁ ih₂ =>
    rw [evalFormula_and, M.satisfies_and_iff, Bool.and_eq_true,
      ih₁ (mem_sub_of_and_left hψ), ih₂ (mem_sub_of_and_right hψ)]
  | or θ₁ θ₂ ih₁ ih₂ =>
    rw [evalFormula_or, M.satisfies_or_iff, Bool.or_eq_true,
      ih₁ (mem_sub_of_or_left hψ), ih₂ (mem_sub_of_or_right hψ)]

end Papers.arxiv_2605_20923
