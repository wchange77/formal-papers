module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Stefano, "Symbolic ω-automata with
   obligations", arXiv:2512.02873, https://arxiv.org/abs/2512.02873. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02873.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Automata Operations, Expressiveness Fragment, and Universal Branching

This module proves the core structural theorems of Section 2 of
Luca Di Stefano, *Symbolic ω-automata with obligations* (`arXiv:2512.02873`):

## Main results

- `ObligationAutomaton.language_prod_eq_inf` (Theorem 1 / `\label{thm:intersect}`, generalized to
  arbitrary Emerson-Lei acceptance): `ℒ(A₁ ⊗ A₂) = ℒ(A₁) ∩ ℒ(A₂)`.
- `ObligationAutomaton.language_sum_eq_sup_of_isPositiveInf`: `ℒ(A₁ ⊕ A₂) = ℒ(A₁) ∪ ℒ(A₂)` for
  positive-`Inf` (including Büchi) obligation automata, `language_sum_assume_guarantee` for the
  `assume`/`guarantee` formula `B(¬α) ⊕ (A ⊗ B(φ))` (`main.tex:1132`), `language_sumEL_eq_sup`
  for arbitrary Emerson-Lei acceptance, and `sum_fin_counterexample` showing `Fin` requires
  gating in `A₁ ⊕ A₂`.
- `ObligationAutomaton.stripObligations_isSymbolic` and
  `ObligationAutomaton.language_le_stripObligations` (Theorem 2 / `\label{thm:fragment}` for
  existential branching): replacing every obligation by `ε` yields a symbolic ω-automaton
  over the same theory with `ℒ(A) ⊆ ℒ(Â)`.
- `UniversalObligationAutomaton`: universal-branching obligation automata with and-states
  (`main.tex:432-485`), proving both `universal_iff_fragment_counterexample` (showing Theorem 2
  fails under the literal "if and only if" all-enabled-arcs DAG semantics of `main.tex:457`)
  and `universal_existentialDAG_fragment` / `universal_alternating_fragment` (showing Theorem 2
  holds unconditionally under existential-DAG and standard alternating run-tree semantics).
-/

public section

namespace Papers.arxiv_2512_02873

open Cslib Cslib.Automata

universe uS uD uV uT uP uQ uE uQ₁ uE₁ uQ₂ uE₂

/-! ### Non-Commutativity Witness for Obligation Product (`main.tex:343-349`) -/

/-- A minimal single-variable theory over `Bool` used for syntactic witnesses and small
counterexamples. -/
@[expose] def boolVarTheory : Theory.{0, 0, 0, 0, 0} where
  SortTy := Unit
  Dom _ := Bool
  Var := Unit
  varSort _ := ()
  Term _ := Bool
  Pred := Bool → Prop
  evalTerm b _ := b
  evalPred p v := p (v ())
  topPred _ := True
  andPred p q b := p b ∧ q b
  eqTerm b₁ b₂ _ := b₁ = b₂
  evalPred_top _ := trivial
  evalPred_and _ _ _ := Iff.rfl
  evalPred_eqTerm _ _ _ := Iff.rfl

/-- Obligation product `o₁ × o₂` is not syntactically commutative (`main.tex:343-346`), even
though `Obligation.prod_semantically_comm` proves semantic commutativity. -/
theorem oblProd_not_comm_syntactic :
    ∃ (o₁ o₂ : Obligation boolVarTheory), o₁.prod o₂ ≠ o₂.prod o₁ := by
  let x0 : boolVarTheory.Var := ()
  let tF : boolVarTheory.Term (boolVarTheory.varSort x0) := false
  let tT : boolVarTheory.Term (boolVarTheory.varSort x0) := true
  refine ⟨Obligation.singleton x0 tF, Obligation.singleton x0 tT, ?_⟩
  intro h
  have h0 := congrArg (fun o ↦ o.toFun x0) h
  rw [Obligation.prod_toFun, Obligation.prod_toFun, Obligation.singleton_toFun_self,
    Obligation.singleton_toFun_self] at h0
  simp only [tF, tT, Option.or] at h0
  exact Bool.false_ne_true (Option.some.inj h0)

/-! ### Product of Obligation Automata (Theorem 1 / `\label{thm:intersect}`) -/

namespace ObligationAutomaton

variable {T : Theory.{uS, uD, uV, uT, uP}} {Q : Type uQ} {E : Type uE} {n : ℕ}
variable {Q₁ : Type uQ₁} {E₁ : Type uE₁} {n₁ : ℕ}
variable {Q₂ : Type uQ₂} {E₂ : Type uE₂} {n₂ : ℕ}

/-- A run in `A₁ ⊗ A₂` is equivalent to a pair of runs in `A₁` and `A₂`. -/
theorem run_prod_iff
    (A₁ : ObligationAutomaton T Q₁ E₁ n₁)
    (A₂ : ObligationAutomaton T Q₂ E₂ n₂)
    (w : T.Word) (ρ : ℕ → E₁ × E₂) :
    (A₁.prod A₂).Run w ρ ↔ A₁.Run w (fun i ↦ (ρ i).1) ∧ A₂.Run w (fun i ↦ (ρ i).2) := by
  constructor
  · intro h
    refine ⟨⟨h.init.1, fun i ↦ congrArg Prod.fst (h.consecutive i), ?_, ?_⟩,
      ⟨h.init.2, fun i ↦ congrArg Prod.snd (h.consecutive i), ?_, ?_⟩⟩
    · intro i
      have hg := h.guard_sat i
      rw [prod_guard, T.evalPred_and, T.evalPred_and] at hg
      exact hg.1.1
    · intro i
      have hg := h.guard_sat i
      have ho := h.obl_sat i
      rw [prod_guard, T.evalPred_and, T.evalPred_and] at hg
      rw [prod_obl] at ho
      exact ((Obligation.prod_semantics _ _ _ _).mp ⟨hg.2, ho⟩).1
    · intro i
      have hg := h.guard_sat i
      rw [prod_guard, T.evalPred_and, T.evalPred_and] at hg
      exact hg.1.2
    · intro i
      have hg := h.guard_sat i
      have ho := h.obl_sat i
      rw [prod_guard, T.evalPred_and, T.evalPred_and] at hg
      rw [prod_obl] at ho
      exact ((Obligation.prod_semantics _ _ _ _).mp ⟨hg.2, ho⟩).2
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨h₁.init, h₂.init⟩, fun i ↦ Prod.ext (h₁.consecutive i) (h₂.consecutive i), ?_, ?_⟩
    · intro i
      rw [prod_guard, T.evalPred_and, T.evalPred_and]
      have hpo := (Obligation.prod_semantics (A₁.obl (ρ i).1) (A₂.obl (ρ i).2)
        (w i) (w (i + 1))).mpr ⟨h₁.obl_sat i, h₂.obl_sat i⟩
      exact ⟨⟨h₁.guard_sat i, h₂.guard_sat i⟩, hpo.1⟩
    · intro i
      rw [prod_obl]
      have hpo := (Obligation.prod_semantics (A₁.obl (ρ i).1) (A₂.obl (ρ i).2)
        (w i) (w (i + 1))).mpr ⟨h₁.obl_sat i, h₂.obl_sat i⟩
      exact hpo.2

/-- Acceptance of a product run decomposes into acceptance of its two projections under
arbitrary Emerson-Lei conditions. -/
theorem acc_prod_iff
    (A₁ : ObligationAutomaton T Q₁ E₁ n₁)
    (A₂ : ObligationAutomaton T Q₂ E₂ n₂)
    (ρ : ℕ → E₁ × E₂) :
    (A₁.prod A₂).acc.Satisfies ((A₁.prod A₂).accTrace ρ) ↔
      A₁.acc.Satisfies (A₁.accTrace (fun i ↦ (ρ i).1)) ∧
        A₂.acc.Satisfies (A₂.accTrace (fun i ↦ (ρ i).2)) := by
  have h1 : (fun i ↦ Fin.castAdd n₂ ⁻¹' (A₁.prod A₂).accTrace ρ i) =
      A₁.accTrace (fun i ↦ (ρ i).1) := by
    funext i; ext k
    rw [Set.mem_preimage, mem_accTrace_iff, mem_accTrace_iff]
    simp [prod_accSet]
  have h2 : (fun i ↦ Fin.natAdd n₁ ⁻¹' (A₁.prod A₂).accTrace ρ i) =
      A₂.accTrace (fun i ↦ (ρ i).2) := by
    funext i; ext k
    rw [Set.mem_preimage, mem_accTrace_iff, mem_accTrace_iff]
    simp [prod_accSet]
  change ((A₁.acc.mapLeft n₂).and (A₂.acc.mapRight n₁)).Satisfies
    ((A₁.prod A₂).accTrace ρ) ↔ _
  rw [EmersonLei.satisfies_and_iff, EmersonLei.satisfies_mapLeft, EmersonLei.satisfies_mapRight,
    h1, h2]

/-- **Theorem 1 (`\label{thm:intersect}`, `main.tex:379-429`, generalized to arbitrary
Emerson-Lei acceptance):** The product `A₁ ⊗ A₂` of any two obligation automata modulo the
same theory recognizes the intersection `ℒ(A₁) ∩ ℒ(A₂)`. In particular, this holds for all
Büchi obligation automata (BOAs). -/
theorem language_prod_eq_inf
    (A₁ : ObligationAutomaton T Q₁ E₁ n₁)
    (A₂ : ObligationAutomaton T Q₂ E₂ n₂) :
    (A₁.prod A₂).language = A₁.language ⊓ A₂.language := by
  apply ωLanguage.mem_ext
  intro w
  rw [ωLanguage.mem_inf, mem_language_iff, mem_language_iff, mem_language_iff]
  constructor
  · rintro ⟨ρ, haccRun⟩
    rcases (acceptingRun_iff _ _ _).mp haccRun with ⟨hrun, hacc⟩
    have hruns := (run_prod_iff A₁ A₂ w ρ).mp hrun
    have haccs := (acc_prod_iff A₁ A₂ ρ).mp hacc
    exact ⟨⟨fun i ↦ (ρ i).1, (acceptingRun_iff _ _ _).mpr ⟨hruns.1, haccs.1⟩⟩,
      ⟨fun i ↦ (ρ i).2, (acceptingRun_iff _ _ _).mpr ⟨hruns.2, haccs.2⟩⟩⟩
  · rintro ⟨⟨ρ₁, haccRun₁⟩, ⟨ρ₂, haccRun₂⟩⟩
    rcases (acceptingRun_iff _ _ _).mp haccRun₁ with ⟨hrun₁, hacc₁⟩
    rcases (acceptingRun_iff _ _ _).mp haccRun₂ with ⟨hrun₂, hacc₂⟩
    refine ⟨fun i ↦ (ρ₁ i, ρ₂ i), (acceptingRun_iff _ _ _).mpr ⟨?_, ?_⟩⟩
    · exact (run_prod_iff A₁ A₂ w (fun i ↦ (ρ₁ i, ρ₂ i))).mpr ⟨hrun₁, hrun₂⟩
    · exact (acc_prod_iff A₁ A₂ (fun i ↦ (ρ₁ i, ρ₂ i))).mpr ⟨hacc₁, hacc₂⟩

/-! ### Sum / Union of Obligation Automata (`main.tex:373-376`, `1132`) -/

/-- Every run of a disjoint sum stays wholly in the left summand or wholly in the right summand. -/
theorem sum_run_cases
    (A₁ : ObligationAutomaton T Q₁ E₁ n₁)
    (A₂ : ObligationAutomaton T Q₂ E₂ n₂)
    (w : T.Word) (ρ : ℕ → E₁ ⊕ E₂)
    (hrun : (A₁.sum A₂).Run w ρ) :
    (∃ ρ₁ : ℕ → E₁, (∀ i, ρ i = Sum.inl (ρ₁ i)) ∧ A₁.Run w ρ₁) ∨
      (∃ ρ₂ : ℕ → E₂, (∀ i, ρ i = Sum.inr (ρ₂ i)) ∧ A₂.Run w ρ₂) := by
  cases h0 : ρ 0 with
  | inl e₀ =>
    have hall : ∀ i, ∃ e₁ : E₁, ρ i = Sum.inl e₁ := by
      intro i
      induction i with
      | zero => exact ⟨e₀, h0⟩
      | succ i ih =>
        rcases ih with ⟨ei, hei⟩
        have hcon := hrun.consecutive i
        rw [hei] at hcon
        cases hnext : ρ (i + 1) with
        | inl e' => exact ⟨e', rfl⟩
        | inr e' =>
          rw [hnext] at hcon
          simp [sum_tgt, sum_src] at hcon
    choose ρ₁ hρ₁ using hall
    left
    refine ⟨ρ₁, hρ₁, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hinit := hrun.init
      rw [hρ₁ 0] at hinit
      rcases hinit with ⟨q, hq, heq⟩ | ⟨q, _, heq⟩
      · simp only [sum_src, Sum.map_inl, Sum.inl.injEq] at heq
        rwa [← heq]
      · simp [sum_src] at heq
    · intro i
      have hcon := hrun.consecutive i
      rw [hρ₁ i, hρ₁ (i + 1)] at hcon
      simpa [sum_tgt, sum_src] using hcon
    · intro i
      have hg := hrun.guard_sat i
      rw [hρ₁ i] at hg
      exact hg
    · intro i
      have ho := hrun.obl_sat i
      rw [hρ₁ i] at ho
      exact ho
  | inr e₀ =>
    have hall : ∀ i, ∃ e₂ : E₂, ρ i = Sum.inr e₂ := by
      intro i
      induction i with
      | zero => exact ⟨e₀, h0⟩
      | succ i ih =>
        rcases ih with ⟨ei, hei⟩
        have hcon := hrun.consecutive i
        rw [hei] at hcon
        cases hnext : ρ (i + 1) with
        | inr e' => exact ⟨e', rfl⟩
        | inl e' =>
          rw [hnext] at hcon
          simp [sum_tgt, sum_src] at hcon
    choose ρ₂ hρ₂ using hall
    right
    refine ⟨ρ₂, hρ₂, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hinit := hrun.init
      rw [hρ₂ 0] at hinit
      rcases hinit with ⟨q, _, heq⟩ | ⟨q, hq, heq⟩
      · simp [sum_src] at heq
      · simp only [sum_src, Sum.map_inr, Sum.inr.injEq] at heq
        rwa [← heq]
    · intro i
      have hcon := hrun.consecutive i
      rw [hρ₂ i, hρ₂ (i + 1)] at hcon
      simpa [sum_tgt, sum_src] using hcon
    · intro i
      have hg := hrun.guard_sat i
      rw [hρ₂ i] at hg
      exact hg
    · intro i
      have ho := hrun.obl_sat i
      rw [hρ₂ i] at ho
      exact ho

private theorem acc_sum_inl_iff
    (A₁ : ObligationAutomaton T Q₁ E₁ n₁)
    (A₂ : ObligationAutomaton T Q₂ E₂ n₂)
    (ρ₁ : ℕ → E₁) :
    (A₁.sum A₂).acc.Satisfies ((A₁.sum A₂).accTrace (fun j ↦ Sum.inl (ρ₁ j))) ↔
      A₁.acc.Satisfies (A₁.accTrace ρ₁) ∨ A₂.acc.Satisfies (fun _ ↦ ∅) := by
  have hL : (fun i ↦ Fin.castAdd n₂ ⁻¹' (A₁.sum A₂).accTrace (fun j ↦ Sum.inl (ρ₁ j)) i) =
      A₁.accTrace ρ₁ := by
    funext i; ext k
    rw [Set.mem_preimage, mem_accTrace_iff, mem_accTrace_iff]
    simp [sum_accSet]
  have hR : (fun i ↦ Fin.natAdd n₁ ⁻¹' (A₁.sum A₂).accTrace (fun j ↦ Sum.inl (ρ₁ j)) i) =
      fun _ ↦ ∅ := by
    funext i; ext k
    rw [Set.mem_preimage, mem_accTrace_iff]
    simp [sum_accSet]
  change ((A₁.acc.mapLeft n₂).or (A₂.acc.mapRight n₁)).Satisfies
    ((A₁.sum A₂).accTrace (fun j ↦ Sum.inl (ρ₁ j))) ↔ _
  rw [EmersonLei.satisfies_or_iff, EmersonLei.satisfies_mapLeft, EmersonLei.satisfies_mapRight,
    hL, hR]

private theorem acc_sum_inr_iff
    (A₁ : ObligationAutomaton T Q₁ E₁ n₁)
    (A₂ : ObligationAutomaton T Q₂ E₂ n₂)
    (ρ₂ : ℕ → E₂) :
    (A₁.sum A₂).acc.Satisfies ((A₁.sum A₂).accTrace (fun j ↦ Sum.inr (ρ₂ j))) ↔
      A₁.acc.Satisfies (fun _ ↦ ∅) ∨ A₂.acc.Satisfies (A₂.accTrace ρ₂) := by
  have hL : (fun i ↦ Fin.castAdd n₂ ⁻¹' (A₁.sum A₂).accTrace (fun j ↦ Sum.inr (ρ₂ j)) i) =
      fun _ ↦ ∅ := by
    funext i; ext k
    rw [Set.mem_preimage, mem_accTrace_iff]
    simp [sum_accSet]
  have hR : (fun i ↦ Fin.natAdd n₁ ⁻¹' (A₁.sum A₂).accTrace (fun j ↦ Sum.inr (ρ₂ j)) i) =
      A₂.accTrace ρ₂ := by
    funext i; ext k
    rw [Set.mem_preimage, mem_accTrace_iff, mem_accTrace_iff]
    simp [sum_accSet]
  change ((A₁.acc.mapLeft n₂).or (A₂.acc.mapRight n₁)).Satisfies
    ((A₁.sum A₂).accTrace (fun j ↦ Sum.inr (ρ₂ j))) ↔ _
  rw [EmersonLei.satisfies_or_iff, EmersonLei.satisfies_mapLeft, EmersonLei.satisfies_mapRight,
    hL, hR]

/-- Disjoint sum `A₁ ⊕ A₂` recognizes `ℒ(A₁) ∪ ℒ(A₂)` whenever neither acceptance condition
accepts the empty trace (in particular for all positive-`Inf` / Büchi obligation automata). -/
theorem language_sum_eq_sup_of_not_empty
    (A₁ : ObligationAutomaton T Q₁ E₁ n₁)
    (A₂ : ObligationAutomaton T Q₂ E₂ n₂)
    (h₁ : ¬ A₁.acc.Satisfies (fun _ ↦ ∅))
    (h₂ : ¬ A₂.acc.Satisfies (fun _ ↦ ∅)) :
    (A₁.sum A₂).language = A₁.language ⊔ A₂.language := by
  apply ωLanguage.mem_ext
  intro w
  rw [ωLanguage.mem_sup, mem_language_iff, mem_language_iff, mem_language_iff]
  constructor
  · rintro ⟨ρ, haccRun⟩
    rcases (acceptingRun_iff _ _ _).mp haccRun with ⟨hrun, hacc⟩
    rcases sum_run_cases A₁ A₂ w ρ hrun with ⟨ρ₁, hρ₁, hrun₁⟩ | ⟨ρ₂, hρ₂, hrun₂⟩
    · have hρeq : ρ = fun j ↦ Sum.inl (ρ₁ j) := funext hρ₁
      rw [hρeq] at hacc
      rcases (acc_sum_inl_iff A₁ A₂ ρ₁).mp hacc with hacc₁ | hfalse
      · exact Or.inl ⟨ρ₁, (acceptingRun_iff _ _ _).mpr ⟨hrun₁, hacc₁⟩⟩
      · exact False.elim (h₂ hfalse)
    · have hρeq : ρ = fun j ↦ Sum.inr (ρ₂ j) := funext hρ₂
      rw [hρeq] at hacc
      rcases (acc_sum_inr_iff A₁ A₂ ρ₂).mp hacc with hfalse | hacc₂
      · exact False.elim (h₁ hfalse)
      · exact Or.inr ⟨ρ₂, (acceptingRun_iff _ _ _).mpr ⟨hrun₂, hacc₂⟩⟩
  · rintro (⟨ρ₁, haccRun₁⟩ | ⟨ρ₂, haccRun₂⟩)
    · rcases (acceptingRun_iff _ _ _).mp haccRun₁ with ⟨hrun₁, hacc₁⟩
      refine ⟨fun i ↦ Sum.inl (ρ₁ i), (acceptingRun_iff _ _ _).mpr ⟨?_, ?_⟩⟩
      · refine ⟨Or.inl ⟨A₁.src (ρ₁ 0), hrun₁.init, rfl⟩,
          fun i ↦ congrArg Sum.inl (hrun₁.consecutive i), hrun₁.guard_sat, hrun₁.obl_sat⟩
      · exact (acc_sum_inl_iff A₁ A₂ ρ₁).mpr (Or.inl hacc₁)
    · rcases (acceptingRun_iff _ _ _).mp haccRun₂ with ⟨hrun₂, hacc₂⟩
      refine ⟨fun i ↦ Sum.inr (ρ₂ i), (acceptingRun_iff _ _ _).mpr ⟨?_, ?_⟩⟩
      · refine ⟨Or.inr ⟨A₂.src (ρ₂ 0), hrun₂.init, rfl⟩,
          fun i ↦ congrArg Sum.inr (hrun₂.consecutive i), hrun₂.guard_sat, hrun₂.obl_sat⟩
      · exact (acc_sum_inr_iff A₁ A₂ ρ₂).mpr (Or.inr hacc₂)

/-- Corollary for positive-`Inf` (including Büchi) obligation automata. -/
theorem language_sum_eq_sup_of_isPositiveInf
    (A₁ : ObligationAutomaton T Q₁ E₁ n₁)
    (A₂ : ObligationAutomaton T Q₂ E₂ n₂)
    (h₁ : A₁.acc.IsPositiveInf) (h₂ : A₂.acc.IsPositiveInf) :
    (A₁.sum A₂).language = A₁.language ⊔ A₂.language :=
  language_sum_eq_sup_of_not_empty A₁ A₂
    (EmersonLei.not_satisfies_empty_of_isPositiveInf h₁)
    (EmersonLei.not_satisfies_empty_of_isPositiveInf h₂)

/-- Exact semantics of the `assume`/`guarantee` combination `B(¬α) ⊕ (A ⊗ B(φ))` (`main.tex:1132`):
holds for an *arbitrary* Emerson-Lei automaton `A` as soon as `B_neg_alpha` and `B_phi` have
positive-`Inf` (e.g. Büchi) acceptance conditions. -/
theorem language_sum_assume_guarantee
    (A : ObligationAutomaton T Q E n)
    (B_neg_alpha : ObligationAutomaton T Q₁ E₁ n₁)
    (B_phi : ObligationAutomaton T Q₂ E₂ n₂)
    (hα : B_neg_alpha.acc.IsPositiveInf) (hφ : B_phi.acc.IsPositiveInf) :
    (B_neg_alpha.sum (A.prod B_phi)).language =
      B_neg_alpha.language ⊔ (A.language ⊓ B_phi.language) := by
  have hprod_ne : ¬ (A.prod B_phi).acc.Satisfies (fun _ ↦ ∅) := by
    change ¬ ((A.acc.mapLeft n₂).and (B_phi.acc.mapRight n)).Satisfies (fun _ ↦ ∅)
    intro hsat
    rw [EmersonLei.satisfies_and_iff, EmersonLei.satisfies_mapRight] at hsat
    exact EmersonLei.not_satisfies_empty_of_isPositiveInf hφ hsat.2
  rw [language_sum_eq_sup_of_not_empty B_neg_alpha (A.prod B_phi)
    (EmersonLei.not_satisfies_empty_of_isPositiveInf hα) hprod_ne,
    language_prod_eq_inf]

private theorem acc_sumEL_inl_iff
    (A₁ : ObligationAutomaton T Q₁ E₁ n₁)
    (A₂ : ObligationAutomaton T Q₂ E₂ n₂)
    (ρ₁ : ℕ → E₁) :
    (A₁.sumEL A₂).acc.Satisfies ((A₁.sumEL A₂).accTrace (fun j ↦ Sum.inl (ρ₁ j))) ↔
      A₁.acc.Satisfies (A₁.accTrace ρ₁) := by
  have hL : (fun i ↦ Fin.castAdd n₂ ⁻¹'
      (Fin.castAdd 2 ⁻¹' (A₁.sumEL A₂).accTrace (fun j ↦ Sum.inl (ρ₁ j)) i)) =
      A₁.accTrace ρ₁ := by
    funext i; ext k
    rw [Set.mem_preimage, Set.mem_preimage, mem_accTrace_iff, mem_accTrace_iff]
    simp [sumEL_accSet]
  have hIndL : { i : ℕ | Fin.natAdd (n₁ + n₂) ⟨0, by decide⟩ ∈
      (A₁.sumEL A₂).accTrace (fun j ↦ Sum.inl (ρ₁ j)) i } = Set.univ := by
    ext i
    rw [Set.mem_ofPred_eq, mem_accTrace_iff]
    simp [sumEL_accSet]
  have hIndR : { i : ℕ | Fin.natAdd (n₁ + n₂) ⟨1, by decide⟩ ∈
      (A₁.sumEL A₂).accTrace (fun j ↦ Sum.inl (ρ₁ j)) i } = ∅ := by
    ext i
    rw [Set.mem_ofPred_eq, mem_accTrace_iff]
    simp [sumEL_accSet]
  change (EmersonLei.or
    ((EmersonLei.inf (Fin.natAdd (n₁ + n₂) ⟨0, by decide⟩)).and
      ((A₁.acc.mapLeft n₂).mapLeft 2))
    ((EmersonLei.inf (Fin.natAdd (n₁ + n₂) ⟨1, by decide⟩)).and
      ((A₂.acc.mapRight n₁).mapLeft 2))).Satisfies
    ((A₁.sumEL A₂).accTrace (fun j ↦ Sum.inl (ρ₁ j))) ↔ _
  rw [EmersonLei.satisfies_or_iff, EmersonLei.satisfies_and_iff, EmersonLei.satisfies_and_iff,
    EmersonLei.satisfies_inf_iff, EmersonLei.satisfies_inf_iff, hIndL, hIndR,
    EmersonLei.satisfies_mapLeft, EmersonLei.satisfies_mapLeft, hL]
  simp [Set.infinite_univ]

private theorem acc_sumEL_inr_iff
    (A₁ : ObligationAutomaton T Q₁ E₁ n₁)
    (A₂ : ObligationAutomaton T Q₂ E₂ n₂)
    (ρ₂ : ℕ → E₂) :
    (A₁.sumEL A₂).acc.Satisfies ((A₁.sumEL A₂).accTrace (fun j ↦ Sum.inr (ρ₂ j))) ↔
      A₂.acc.Satisfies (A₂.accTrace ρ₂) := by
  have hR : (fun i ↦ Fin.natAdd n₁ ⁻¹'
      (Fin.castAdd 2 ⁻¹' (A₁.sumEL A₂).accTrace (fun j ↦ Sum.inr (ρ₂ j)) i)) =
      A₂.accTrace ρ₂ := by
    funext i; ext k
    rw [Set.mem_preimage, Set.mem_preimage, mem_accTrace_iff, mem_accTrace_iff]
    simp [sumEL_accSet]
  have hIndL : { i : ℕ | Fin.natAdd (n₁ + n₂) ⟨0, by decide⟩ ∈
      (A₁.sumEL A₂).accTrace (fun j ↦ Sum.inr (ρ₂ j)) i } = ∅ := by
    ext i
    rw [Set.mem_ofPred_eq, mem_accTrace_iff]
    simp [sumEL_accSet]
  have hIndR : { i : ℕ | Fin.natAdd (n₁ + n₂) ⟨1, by decide⟩ ∈
      (A₁.sumEL A₂).accTrace (fun j ↦ Sum.inr (ρ₂ j)) i } = Set.univ := by
    ext i
    rw [Set.mem_ofPred_eq, mem_accTrace_iff]
    simp [sumEL_accSet]
  change (EmersonLei.or
    ((EmersonLei.inf (Fin.natAdd (n₁ + n₂) ⟨0, by decide⟩)).and
      ((A₁.acc.mapLeft n₂).mapLeft 2))
    ((EmersonLei.inf (Fin.natAdd (n₁ + n₂) ⟨1, by decide⟩)).and
      ((A₂.acc.mapRight n₁).mapLeft 2))).Satisfies
    ((A₁.sumEL A₂).accTrace (fun j ↦ Sum.inr (ρ₂ j))) ↔ _
  rw [EmersonLei.satisfies_or_iff, EmersonLei.satisfies_and_iff, EmersonLei.satisfies_and_iff,
    EmersonLei.satisfies_inf_iff, EmersonLei.satisfies_inf_iff, hIndL, hIndR]
  simp [Set.infinite_univ, EmersonLei.satisfies_mapLeft, EmersonLei.satisfies_mapRight, hR]

/-- The gated Emerson-Lei sum `A₁ ⊕_EL A₂` recognizes `ℒ(A₁) ∪ ℒ(A₂)` for arbitrary Emerson-Lei
acceptance conditions (including `Fin` and `true`). -/
theorem language_sumEL_eq_sup
    (A₁ : ObligationAutomaton T Q₁ E₁ n₁)
    (A₂ : ObligationAutomaton T Q₂ E₂ n₂) :
    (A₁.sumEL A₂).language = A₁.language ⊔ A₂.language := by
  apply ωLanguage.mem_ext
  intro w
  rw [ωLanguage.mem_sup, mem_language_iff, mem_language_iff, mem_language_iff]
  constructor
  · rintro ⟨ρ, haccRun⟩
    rcases (acceptingRun_iff _ _ _).mp haccRun with ⟨hrun, hacc⟩
    have hrun' : (A₁.sum A₂).Run w ρ :=
      ⟨hrun.init, hrun.consecutive, hrun.guard_sat, hrun.obl_sat⟩
    rcases sum_run_cases A₁ A₂ w ρ hrun' with ⟨ρ₁, hρ₁, hrun₁⟩ | ⟨ρ₂, hρ₂, hrun₂⟩
    · have hρeq : ρ = fun j ↦ Sum.inl (ρ₁ j) := funext hρ₁
      rw [hρeq] at hacc
      exact Or.inl ⟨ρ₁, (acceptingRun_iff _ _ _).mpr ⟨hrun₁, (acc_sumEL_inl_iff A₁ A₂ ρ₁).mp hacc⟩⟩
    · have hρeq : ρ = fun j ↦ Sum.inr (ρ₂ j) := funext hρ₂
      rw [hρeq] at hacc
      exact Or.inr ⟨ρ₂, (acceptingRun_iff _ _ _).mpr ⟨hrun₂, (acc_sumEL_inr_iff A₁ A₂ ρ₂).mp hacc⟩⟩
  · rintro (⟨ρ₁, haccRun₁⟩ | ⟨ρ₂, haccRun₂⟩)
    · rcases (acceptingRun_iff _ _ _).mp haccRun₁ with ⟨hrun₁, hacc₁⟩
      refine ⟨fun i ↦ Sum.inl (ρ₁ i), (acceptingRun_iff _ _ _).mpr ⟨?_, ?_⟩⟩
      · refine ⟨Or.inl ⟨A₁.src (ρ₁ 0), hrun₁.init, rfl⟩,
          fun i ↦ congrArg Sum.inl (hrun₁.consecutive i), hrun₁.guard_sat, hrun₁.obl_sat⟩
      · exact (acc_sumEL_inl_iff A₁ A₂ ρ₁).mpr hacc₁
    · rcases (acceptingRun_iff _ _ _).mp haccRun₂ with ⟨hrun₂, hacc₂⟩
      refine ⟨fun i ↦ Sum.inr (ρ₂ i), (acceptingRun_iff _ _ _).mpr ⟨?_, ?_⟩⟩
      · refine ⟨Or.inr ⟨A₂.src (ρ₂ 0), hrun₂.init, rfl⟩,
          fun i ↦ congrArg Sum.inr (hrun₂.consecutive i), hrun₂.guard_sat, hrun₂.obl_sat⟩
      · exact (acc_sumEL_inr_iff A₁ A₂ ρ₂).mpr hacc₂

/-- Concrete witness that the ungated sum `A₁ ⊕ A₂` with acceptance `Acc₁ ∨ Acc₂`
(`main.tex:373-376`) fails to satisfy `ℒ(A₁ ⊕ A₂) = ℒ(A₁) ∪ ℒ(A₂)` when a summand uses
`Fin(k)`: both finite automata satisfy all standing hypotheses (non-empty `I` and `F`) and
have empty languages, yet their ungated sum accepts every word. -/
theorem sum_fin_counterexample :
    ∃ (A₁ A₂ : ObligationAutomaton boolVarTheory Unit Unit 1),
      A₁.HasNonemptyAccSets ∧ A₂.HasNonemptyAccSets ∧
      A₁.initial.Nonempty ∧ A₂.initial.Nonempty ∧
      A₁.language = ⊥ ∧ A₂.language = ⊥ ∧
      (A₁.sum A₂).language ≠ A₁.language ⊔ A₂.language := by
  let A₁ : ObligationAutomaton boolVarTheory Unit Unit 1 := {
    src := fun _ ↦ ()
    tgt := fun _ ↦ ()
    guard := fun _ ↦ boolVarTheory.topPred
    obl := fun _ ↦ Obligation.empty
    initial := Set.univ
    accSet := fun _ ↦ Set.univ
    acc := EmersonLei.coBuchi
  }
  let A₂ : ObligationAutomaton boolVarTheory Unit Unit 1 := {
    src := fun _ ↦ ()
    tgt := fun _ ↦ ()
    guard := fun _ ↦ boolVarTheory.topPred
    obl := fun _ ↦ Obligation.empty
    initial := Set.univ
    accSet := fun _ ↦ Set.univ
    acc := EmersonLei.false
  }
  have hL₁ : A₁.language = ⊥ := by
    apply ωLanguage.mem_ext
    intro w
    simp only [ωLanguage.notMem_bot, iff_false, mem_language_iff]
    rintro ⟨ρ, haccRun⟩
    have hacc := ((acceptingRun_iff _ _ _).mp haccRun).2
    rw [EmersonLei.satisfies_coBuchi_iff] at hacc
    have huniv : { i : ℕ | (0 : Fin 1) ∈ A₁.accTrace ρ i } = Set.univ := by
      ext i
      simp [A₁, mem_accTrace_iff]
    exact Set.infinite_univ (huniv ▸ hacc)
  have hL₂ : A₂.language = ⊥ := by
    apply ωLanguage.mem_ext
    intro w
    simp only [ωLanguage.notMem_bot, iff_false, mem_language_iff]
    rintro ⟨ρ, haccRun⟩
    exact EmersonLei.satisfies_false _ ((acceptingRun_iff _ _ _).mp haccRun).2
  refine ⟨A₁, A₂,
    (hasNonemptyAccSets_iff _).mpr (fun _ ↦ ⟨(), trivial⟩),
    (hasNonemptyAccSets_iff _).mpr (fun _ ↦ ⟨(), trivial⟩),
    ⟨(), trivial⟩, ⟨(), trivial⟩, hL₁, hL₂, ?_⟩
  intro heq
  let w0 : boolVarTheory.Word := ωSequence.const (fun _ ↦ false)
  have hmem : w0 ∈ (A₁.sum A₂).language := by
    refine ⟨fun _ ↦ Sum.inr (), (acceptingRun_iff _ _ _).mpr ⟨?_, ?_⟩⟩
    · refine ⟨Or.inr ⟨(), trivial, rfl⟩, fun _ ↦ rfl, fun _ ↦ trivial,
        fun _ ↦ Obligation.satisfies_empty _ _⟩
    · exact (acc_sum_inr_iff A₁ A₂ (fun _ ↦ ())).mpr
        (Or.inl (by rw [EmersonLei.satisfies_coBuchi_iff]; simp))
  rw [heq, hL₁, hL₂, sup_idem] at hmem
  exact ωLanguage.notMem_bot w0 hmem

/-! ### Theorem 2 (`\label{thm:fragment}`, `main.tex:498-521`): Existential Branching -/

/-- **Theorem 2, Part 1 (`\label{thm:fragment}`, `main.tex:503`):** Replacing every obligation of
`A` by `ε` produces a symbolic ω-automaton over the same theory. -/
theorem stripObligations_isSymbolic (A : ObligationAutomaton T Q E n) :
    A.stripObligations.IsSymbolic := by
  rw [isSymbolic_iff]
  intro _
  rfl

/-- **Theorem 2, Part 2 (`\label{thm:fragment}`, `main.tex:504`):** Under existential branching,
`ℒ(A) ⊆ ℒ(Â)`. -/
theorem language_le_stripObligations (A : ObligationAutomaton T Q E n) :
    A.language ≤ A.stripObligations.language := by
  intro w hw
  rcases hw with ⟨ρ, haccRun⟩
  rcases (acceptingRun_iff _ _ _).mp haccRun with ⟨hrun, hacc⟩
  refine ⟨ρ, (acceptingRun_iff _ _ _).mpr ⟨?_, ?_⟩⟩
  · exact ⟨hrun.init, hrun.consecutive, hrun.guard_sat, fun _ ↦ Obligation.satisfies_empty _ _⟩
  · have htrace : A.stripObligations.accTrace ρ = A.accTrace ρ := by
      funext i; ext k
      rw [mem_accTrace_iff, mem_accTrace_iff]
      rfl
    rw [htrace]
    exact hacc

/-- Combined statement of Theorem 2 for existential-branching
obligation automata. -/
theorem thm_fragment_existential (A : ObligationAutomaton T Q E n) :
    A.stripObligations.IsSymbolic ∧ A.language ≤ A.stripObligations.language :=
  ⟨stripObligations_isSymbolic A, language_le_stripObligations A⟩

end ObligationAutomaton

/-! ### Universal Branching (`main.tex:432-485`) and Theorem 2 Analysis -/

/-- A non-empty finite conjunction of states ("and-state", `main.tex:436-438`). -/
@[ext]
structure AndState (Q : Type uQ) where
  /-- Underlying set of states in the conjunction. -/
  states : Set Q
  /-- Every and-state is non-empty. -/
  nonempty : states.Nonempty
  /-- Every and-state is a finite conjunction `{q₁, …, qₙ}`. -/
  finite : states.Finite

namespace AndState

/-- Singleton and-state `{q}`. -/
def singleton {Q : Type uQ} (q : Q) : AndState Q where
  states := {q}
  nonempty := Set.singleton_nonempty q
  finite := Set.finite_singleton q

theorem mem_singleton_iff {Q : Type uQ} {q q' : Q} :
    q' ∈ (singleton q).states ↔ q' = q := Set.mem_singleton_iff

end AndState

/-- An obligation automaton with universal branching (`main.tex:432-442`): initial states are
and-states and each edge targets an and-state `Z`. -/
structure UniversalObligationAutomaton (T : Theory.{uS, uD, uV, uT, uP})
    (Q : Type uQ) (E : Type uE) (n : ℕ) where
  /-- Source state `q ∈ Q` of each edge. -/
  src : E → Q
  /-- Guard predicate `γ ∈ Pr(V)` on each edge. -/
  guard : E → T.Pred
  /-- Obligation `o` on each edge. -/
  obl : E → Obligation T
  /-- Non-empty target and-state `Z` of each edge. -/
  tgt : E → AndState Q
  /-- Initial and-states `I`. -/
  initial : Set (AndState Q)
  /-- Acceptance sets `F_k ⊆ R`. -/
  accSet : Fin n → Set E
  /-- Emerson-Lei acceptance condition `Acc`. -/
  acc : EmersonLei n

namespace UniversalObligationAutomaton

variable {T : Theory.{uS, uD, uV, uT, uP}} {Q : Type uQ} {E : Type uE} {n : ℕ}

/-- Standing non-emptiness conditions on a universal-branching automaton (`main.tex:256, 440`). -/
def HasStandingHyps (A : UniversalObligationAutomaton T Q E n) : Prop :=
  Finite Q ∧ Finite E ∧ A.initial.Nonempty ∧ ∀ k : Fin n, (A.accSet k).Nonempty

/-- A universal-branching automaton is symbolic iff every edge carries the empty obligation. -/
def IsSymbolic (A : UniversalObligationAutomaton T Q E n) : Prop :=
  ∀ e : E, A.obl e = Obligation.empty

theorem isSymbolic_iff (A : UniversalObligationAutomaton T Q E n) :
    A.IsSymbolic ↔ ∀ e : E, A.obl e = Obligation.empty := by rfl

/-- Stripping all obligations from a universal-branching automaton (`\hat{\mathcal{A}}`). -/
@[expose] def stripObligations (A : UniversalObligationAutomaton T Q E n) :
    UniversalObligationAutomaton T Q E n where
  src := A.src
  guard := A.guard
  obl _ := Obligation.empty
  tgt := A.tgt
  initial := A.initial
  accSet := A.accSet
  acc := A.acc

theorem stripObligations_isSymbolic (A : UniversalObligationAutomaton T Q E n) :
    A.stripObligations.IsSymbolic := by
  intro _
  rfl

/-- Conditions (1)–(7) (`main.tex:455-466`) for a transition arc from and-state `Z` to and-state
`Z'` with accepting indices `f` at step `i` over word `w`. -/
def ValidArc (A : UniversalObligationAutomaton T Q E n)
    (w : T.Word) (i : ℕ) (Z Z' : AndState Q) (f : Set (Fin n)) : Prop :=
  ∃ choose : (q : Q) → q ∈ Z.states → E,
    (∀ q hq, A.src (choose q hq) = q) ∧
    Z'.states = ⋃ (q : Q) (hq : q ∈ Z.states), (A.tgt (choose q hq)).states ∧
    f = { k : Fin n | ∃ q hq, choose q hq ∈ A.accSet k } ∧
    (∀ q hq, T.evalPred (A.guard (choose q hq)) (w i)) ∧
    (∀ q hq, (A.obl (choose q hq)).Satisfies (w i) (w (i + 1)))

/-- Equivalence of `ValidArc` with the explicit list-conjunction (`γ = ⋀_j γ_j`) and iterated
obligation-product (`o = o₁ × … × oₙ`) formulation of conditions (1)–(7) (`main.tex:458-466`),
with one chosen edge `e_j ∈ R_{q_j}` per state `q_j ∈ Z`. -/
theorem validArc_iff_list_form (A : UniversalObligationAutomaton T Q E n)
    (w : T.Word) (i : ℕ) (Z Z' : AndState Q) (f : Set (Fin n)) :
    A.ValidArc w i Z Z' f ↔
      ∃ (es : List E),
        (es.map A.src).Nodup ∧
        (∀ q ∈ Z.states, ∃ e ∈ es, A.src e = q) ∧
        (∀ e ∈ es, A.src e ∈ Z.states) ∧
        Z'.states = ⋃ e ∈ es, (A.tgt e).states ∧
        f = { k : Fin n | ∃ e ∈ es, e ∈ A.accSet k } ∧
        T.evalPred (T.andPred (T.conjList (es.map A.guard))
          (Obligation.overlapGuardList (es.map A.obl))) (w i) ∧
        (Obligation.prodList (es.map A.obl)).Satisfies (w i) (w (i + 1)) := by
  classical
  constructor
  · rintro ⟨choose, hsrc, hZ', hf, hguard, hobl⟩
    let qs : List Q := Z.finite.toFinset.toList
    have hqs : ∀ q, q ∈ qs ↔ q ∈ Z.states := by
      intro q
      simp [qs]
    let es : List E := qs.pmap (fun q hq ↦ choose q ((hqs q).mp hq)) (fun _ h ↦ h)
    have hmem_es : ∀ e, e ∈ es ↔ ∃ q hq, choose q hq = e := by
      intro e
      constructor
      · intro he
        rcases List.mem_pmap.mp he with ⟨q, hq, rfl⟩
        exact ⟨q, (hqs q).mp hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact List.mem_pmap.mpr ⟨q, (hqs q).mpr hq, rfl⟩
    have hmap_src : es.map A.src = qs := by
      rw [List.map_pmap]
      have hcongr : qs.pmap (fun q hq ↦ A.src (choose q ((hqs q).mp hq))) (fun _ h ↦ h) =
          qs.pmap (fun q _ ↦ q) (fun _ h ↦ h) := by
        apply List.pmap_congr_left
        intro q hq _ _
        exact hsrc q ((hqs q).mp hq)
      rw [hcongr, List.pmap_eq_map, List.map_id']
    refine ⟨es, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmap_src]
      exact Finset.nodup_toList _
    · intro q hq
      exact ⟨choose q hq, (hmem_es _).mpr ⟨q, hq, rfl⟩, hsrc q hq⟩
    · intro e he
      rcases (hmem_es e).mp he with ⟨q, hq, rfl⟩
      rwa [hsrc q hq]
    · rw [hZ']
      ext s
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨q, hq, hs⟩
        exact ⟨choose q hq, (hmem_es _).mpr ⟨q, hq, rfl⟩, hs⟩
      · rintro ⟨e, he, hs⟩
        rcases (hmem_es e).mp he with ⟨q, hq, rfl⟩
        exact ⟨q, hq, hs⟩
    · rw [hf]
      ext k
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨q, hq, hk⟩
        exact ⟨choose q hq, (hmem_es _).mpr ⟨q, hq, rfl⟩, hk⟩
      · rintro ⟨e, he, hk⟩
        rcases (hmem_es e).mp he with ⟨q, hq, rfl⟩
        exact ⟨q, hq, hk⟩
    · rw [T.evalPred_and, Theory.evalPred_conjList]
      have hobls : ∀ o ∈ es.map A.obl, o.Satisfies (w i) (w (i + 1)) := by
        intro o ho
        rcases List.mem_map.mp ho with ⟨e, he, rfl⟩
        rcases (hmem_es e).mp he with ⟨q, hq, rfl⟩
        exact hobl q hq
      refine ⟨?_, ((Obligation.prodList_semantics _ _ _).mpr hobls).1⟩
      intro p hp
      rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
      rcases (hmem_es e).mp he with ⟨q, hq, rfl⟩
      exact hguard q hq
    · have hobls : ∀ o ∈ es.map A.obl, o.Satisfies (w i) (w (i + 1)) := by
        intro o ho
        rcases List.mem_map.mp ho with ⟨e, he, rfl⟩
        rcases (hmem_es e).mp he with ⟨q, hq, rfl⟩
        exact hobl q hq
      exact ((Obligation.prodList_semantics _ _ _).mpr hobls).2
  · rintro ⟨es, hnodup, hcov, hdom, hZ', hf, hguard, hobl⟩
    rw [T.evalPred_and, Theory.evalPred_conjList] at hguard
    have hobls := (Obligation.prodList_semantics (es.map A.obl) (w i) (w (i + 1))).mp
      ⟨hguard.2, hobl⟩
    have huniq : ∀ e₁ ∈ es, ∀ e₂ ∈ es, A.src e₁ = A.src e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hsrc_eq
      rcases List.getElem_of_mem he₁ with ⟨i₁, hi₁, rfl⟩
      rcases List.getElem_of_mem he₂ with ⟨i₂, hi₂, rfl⟩
      have hlen₁ : i₁ < (es.map A.src).length := by simpa using hi₁
      have hlen₂ : i₂ < (es.map A.src).length := by simpa using hi₂
      have hmap_eq : (es.map A.src)[(⟨i₁, hlen₁⟩ : Fin (es.map A.src).length).val] =
          (es.map A.src)[(⟨i₂, hlen₂⟩ : Fin (es.map A.src).length).val] := by
        simpa using hsrc_eq
      have hfin_eq : (⟨i₁, hlen₁⟩ : Fin (es.map A.src).length) = ⟨i₂, hlen₂⟩ :=
        (List.nodup_iff_injective_getElem.mp hnodup) hmap_eq
      have hi_eq : i₁ = i₂ := congrArg Fin.val hfin_eq
      subst hi_eq
      rfl
    let choose : (q : Q) → q ∈ Z.states → E :=
      fun q hq ↦ Classical.choose (hcov q hq)
    have hchoose_mem : ∀ q hq, choose q hq ∈ es :=
      fun q hq ↦ (Classical.choose_spec (hcov q hq)).1
    have hchoose_src : ∀ q hq, A.src (choose q hq) = q :=
      fun q hq ↦ (Classical.choose_spec (hcov q hq)).2
    have hmem_iff : ∀ e, e ∈ es ↔ ∃ q hq, choose q hq = e := by
      intro e
      constructor
      · intro he
        refine ⟨A.src e, hdom e he, ?_⟩
        exact huniq (choose (A.src e) (hdom e he)) (hchoose_mem (A.src e) (hdom e he)) e he
          (hchoose_src (A.src e) (hdom e he))
      · rintro ⟨q, hq, rfl⟩
        exact hchoose_mem q hq
    refine ⟨choose, hchoose_src, ?_, ?_, ?_, ?_⟩
    · rw [hZ']
      ext s
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨e, he, hs⟩
        rcases (hmem_iff e).mp he with ⟨q, hq, rfl⟩
        exact ⟨q, hq, hs⟩
      · rintro ⟨q, hq, hs⟩
        exact ⟨choose q hq, hchoose_mem q hq, hs⟩
    · rw [hf]
      ext k
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e, he, hk⟩
        rcases (hmem_iff e).mp he with ⟨q, hq, rfl⟩
        exact ⟨q, hq, hk⟩
      · rintro ⟨q, hq, hk⟩
        exact ⟨choose q hq, hchoose_mem q hq, hk⟩
    · intro q hq
      exact hguard.1 (A.guard (choose q hq)) (List.mem_map.mpr ⟨choose q hq, hchoose_mem q hq, rfl⟩)
    · intro q hq
      exact hobls (A.obl (choose q hq)) (List.mem_map.mpr ⟨choose q hq, hchoose_mem q hq, rfl⟩)

/-- A layered run DAG for a universal-branching automaton (`main.tex:443-453`): nodes at depth
`i` are labelled by and-states, the unique root at depth `0` is labelled by an element of `I`,
every node has at least one outgoing arc, and arcs carry accepting-index sets `f`. -/
structure RunDAG (A : UniversalObligationAutomaton T Q E n) where
  /-- Nodes at depth `i : ℕ`. -/
  Node : ℕ → Type uQ
  /-- Unique root node at depth `0`. -/
  root : Node 0
  /-- And-state labelling each node. -/
  label : ∀ {i : ℕ}, Node i → AndState Q
  /-- The root is labelled by an initial and-state. -/
  root_init : label root ∈ A.initial
  /-- Directed arcs from depth `i` to depth `i + 1` carrying accepting-index set `f`. -/
  arc : ∀ {i : ℕ}, Node i → Node (i + 1) → Set (Fin n) → Prop
  /-- Every node has at least one outgoing arc (so every maximal path is infinite). -/
  serial : ∀ {i : ℕ} (u : Node i), ∃ v f, arc u v f

/-- A branch of a run DAG is an infinite path from `root` together with its arc accepting
indices (`main.tex:479-480`). -/
def RunDAG.IsBranch {A : UniversalObligationAutomaton T Q E n}
    (D : A.RunDAG) (p : ∀ i, D.Node i) (f : ℕ → Set (Fin n)) : Prop :=
  p 0 = D.root ∧ ∀ i, D.arc (p i) (p (i + 1)) (f i)

/-- A run DAG is accepting iff every branch satisfies `A.acc` (`main.tex:484`). -/
def RunDAG.IsAccepting {A : UniversalObligationAutomaton T Q E n}
    (D : A.RunDAG) : Prop :=
  ∀ p f, D.IsBranch p f → A.acc.Satisfies f

/-- **Literal "if and only if" DAG semantics (`main.tex:457`):** an arc labelled `f` to a node
labelled `Z'` exists from `u` *if and only if* `ValidArc A w i (D.label u) Z' f` holds. -/
def RunDAG.IsLiteralRun {A : UniversalObligationAutomaton T Q E n}
    (D : A.RunDAG) (w : T.Word) : Prop :=
  (∀ {i : ℕ} (u : D.Node i) (v : D.Node (i + 1)) (f : Set (Fin n)),
    D.arc u v f → A.ValidArc w i (D.label u) (D.label v) f) ∧
  (∀ {i : ℕ} (u : D.Node i) (Z' : AndState Q) (f : Set (Fin n)),
    A.ValidArc w i (D.label u) Z' f → ∃ v : D.Node (i + 1), D.label v = Z' ∧ D.arc u v f)

/-- Language recognized under the literal "if and only if" DAG semantics. -/
def languageLiteralDAG (A : UniversalObligationAutomaton T Q E n) :
    ωLanguage T.Valuation :=
  { w | ∃ D : A.RunDAG, D.IsLiteralRun w ∧ D.IsAccepting }

/-- **Repaired "only if" existential-DAG semantics:** every arc in `D` satisfies `ValidArc`
(without forcing every other enabled arc to be added to the DAG). -/
def RunDAG.IsExistentialRun {A : UniversalObligationAutomaton T Q E n}
    (D : A.RunDAG) (w : T.Word) : Prop :=
  ∀ {i : ℕ} (u : D.Node i) (v : D.Node (i + 1)) (f : Set (Fin n)),
    D.arc u v f → A.ValidArc w i (D.label u) (D.label v) f

/-- Language recognized under the repaired existential-DAG ("only if") semantics. -/
def languageExistentialDAG (A : UniversalObligationAutomaton T Q E n) :
    ωLanguage T.Valuation :=
  { w | ∃ D : A.RunDAG, D.IsExistentialRun w ∧ D.IsAccepting }

/-- **Theorem 2 for universal branching under repaired existential-DAG
("only if") semantics:** `ℒ_DAG(A) ⊆ ℒ_DAG(Â)` holds unconditionally. -/
theorem universal_existentialDAG_fragment (A : UniversalObligationAutomaton T Q E n) :
    A.stripObligations.IsSymbolic ∧
      A.languageExistentialDAG ≤ A.stripObligations.languageExistentialDAG := by
  refine ⟨stripObligations_isSymbolic A, ?_⟩
  intro w hw
  rcases hw with ⟨D, hrun, hacc⟩
  let D' : A.stripObligations.RunDAG := {
    Node := D.Node
    root := D.root
    label := D.label
    root_init := D.root_init
    arc := D.arc
    serial := D.serial
  }
  refine ⟨D', ?_, hacc⟩
  intro i u v f harc
  rcases hrun u v f harc with ⟨choose, hsrc, hZ', hf, hguard, _⟩
  exact ⟨choose, hsrc, hZ', hf, hguard, fun _ _ ↦ Obligation.satisfies_empty _ _⟩

/-- **Counterexample to Theorem 2 (`\label{thm:fragment}`, `main.tex:504`) under the literal
"if and only if" DAG semantics (`main.tex:457`):** There exists a finite 2-state, 3-edge Büchi
universal-branching obligation automaton `A` satisfying all standing hypotheses (`Finite State`,
`Finite Edge`, non-empty `I`, non-empty `F_0`) such that `ℒ_iff(A) ⊈ ℒ_iff(Â)`. Stripping the
obligation on the edge to the non-accepting sink unblocks a non-accepting branch in `Â`. -/
theorem universal_iff_fragment_counterexample :
    ∃ (A : UniversalObligationAutomaton boolVarTheory Bool (Fin 3) 1),
      A.HasStandingHyps ∧
      ¬ (A.languageLiteralDAG ≤ A.stripObligations.languageLiteralDAG) := by
  let eGood : Fin 3 := 0
  let eBad : Fin 3 := 1
  let eSink : Fin 3 := 2
  let A : UniversalObligationAutomaton boolVarTheory Bool (Fin 3) 1 := {
    src := fun e ↦ if e = eSink then true else false
    guard := fun _ ↦ boolVarTheory.topPred
    obl := fun e ↦ if e = eBad then Obligation.singleton (T := boolVarTheory) () true
      else Obligation.empty
    tgt := fun e ↦ if e = eGood then AndState.singleton false else AndState.singleton true
    initial := {AndState.singleton false}
    accSet := fun _ ↦ {eGood}
    acc := EmersonLei.buchi
  }
  have hstanding : A.HasStandingHyps :=
    ⟨inferInstance, inferInstance, Set.singleton_nonempty _, fun _ ↦ Set.singleton_nonempty eGood⟩
  refine ⟨A, hstanding, ?_⟩
  intro hsub
  let w0 : boolVarTheory.Word := ωSequence.const (fun _ ↦ false)
  have hmemA : w0 ∈ A.languageLiteralDAG := by
    let D : A.RunDAG := {
      Node := fun _ ↦ Unit
      root := ()
      label := fun _ ↦ AndState.singleton false
      root_init := Set.mem_singleton _
      arc := fun _ _ f ↦ f = Set.univ
      serial := fun _ ↦ ⟨(), Set.univ, rfl⟩
    }
    refine ⟨D, ⟨?_, ?_⟩, ?_⟩
    · intro i u v f harc
      subst harc
      refine ⟨fun _ _ ↦ eGood, ?_, ?_, ?_, fun _ _ ↦ trivial, ?_⟩
      · intro q hq
        have hqf : q = false := AndState.mem_singleton_iff.mp hq
        subst hqf
        rfl
      · ext s
        simp only [D, A, eGood, Set.mem_iUnion, exists_prop]
        simp [AndState.mem_singleton_iff]
      · ext k
        simp only [D, A, eGood, Set.mem_univ, true_iff, Set.mem_ofPred_eq]
        exact ⟨false, AndState.mem_singleton_iff.mpr rfl, Set.mem_singleton _⟩
      · intro _ _
        exact Obligation.satisfies_empty _ _
    · intro i u Z' f hvalid
      rcases hvalid with ⟨choose, hsrc, hZ', hf, _, hobl⟩
      have h0 : false ∈ (D.label u).states := AndState.mem_singleton_iff.mpr rfl
      have hce_src : A.src (choose false h0) = false := hsrc false h0
      have hce_obl : (A.obl (choose false h0)).Satisfies (w0 i) (w0 (i + 1)) := hobl false h0
      have hce_eq : choose false h0 = eGood := by
        cases h : choose false h0 with
        | mk val hlt =>
          match val, hlt with
          | 0, _ => rfl
          | 1, hlt1 =>
            exfalso
            rw [h] at hce_obl
            let x0 : boolVarTheory.Var := ()
            let tT : boolVarTheory.Term (boolVarTheory.varSort x0) := true
            have h1 : A.obl ⟨1, hlt1⟩ = Obligation.singleton x0 tT := rfl
            rw [h1, Obligation.satisfies_singleton] at hce_obl
            change false = true at hce_obl
            exact Bool.false_ne_true hce_obl
          | 2, _ =>
            exfalso
            rw [h] at hce_src
            simp [A, eSink] at hce_src
      refine ⟨(), ?_, ?_⟩
      · ext s
        rw [hZ']
        simp only [D, AndState.mem_singleton_iff, Set.mem_iUnion]
        constructor
        · intro hs
          exact ⟨false, rfl, by simpa [hce_eq, A, eGood, AndState.mem_singleton_iff] using hs⟩
        · rintro ⟨q, rfl, hs⟩
          simpa [hce_eq, A, eGood, AndState.mem_singleton_iff] using hs
      · rw [hf]
        ext k
        simp only [Set.mem_univ, iff_true, Set.mem_ofPred_eq]
        exact ⟨false, h0, by simp [hce_eq, A, eGood]⟩
    · intro p f hbr
      have hf : ∀ i, f i = Set.univ := fun i ↦ hbr.2 i
      have huniv : { i : ℕ | (0 : Fin 1) ∈ f i } = Set.univ := by
        ext i
        simp [hf i]
      rw [EmersonLei.satisfies_buchi_iff, huniv]
      exact Set.infinite_univ
  have hmemHat : w0 ∈ A.stripObligations.languageLiteralDAG := hsub hmemA
  rcases hmemHat with ⟨D, ⟨_, hcomp⟩, hacc⟩
  have hroot : D.label D.root = AndState.singleton false := Set.mem_singleton_iff.mp D.root_init
  have hstep0 : A.stripObligations.ValidArc w0 0 (D.label D.root) (AndState.singleton true) ∅ := by
    rw [hroot]
    refine ⟨fun _ _ ↦ eBad, ?_, ?_, ?_, fun _ _ ↦ trivial,
      fun _ _ ↦ Obligation.satisfies_empty _ _⟩
    · intro q hq
      have hqf : q = false := AndState.mem_singleton_iff.mp hq
      subst hqf
      rfl
    · ext s
      simp [A, stripObligations, eBad, eGood, AndState.mem_singleton_iff]
    · ext k
      simp [A, stripObligations, eBad, eGood]
  rcases hcomp D.root (AndState.singleton true) ∅ hstep0 with ⟨v₁, hv₁_lab, harc₀⟩
  have hsink_step : ∀ (i : ℕ) (u : D.Node i), D.label u = AndState.singleton true →
      ∃ v : D.Node (i + 1), D.label v = AndState.singleton true ∧ D.arc u v ∅ := by
    intro i u hu
    have hval : A.stripObligations.ValidArc w0 i (D.label u) (AndState.singleton true) ∅ := by
      rw [hu]
      refine ⟨fun _ _ ↦ eSink, ?_, ?_, ?_, fun _ _ ↦ trivial,
        fun _ _ ↦ Obligation.satisfies_empty _ _⟩
      · intro q hq
        have hqt : q = true := AndState.mem_singleton_iff.mp hq
        subst hqt
        rfl
      · ext s
        simp [A, stripObligations, eSink, eGood, AndState.mem_singleton_iff]
      · ext k
        simp [A, stripObligations, eSink, eGood]
    exact hcomp u (AndState.singleton true) ∅ hval
  let buildTail : (k : ℕ) → { u : D.Node (k + 1) // D.label u = AndState.singleton true } :=
    Nat.rec ⟨v₁, hv₁_lab⟩ fun k prev ↦
      ⟨Classical.choose (hsink_step (k + 1) prev.1 prev.2),
        (Classical.choose_spec (hsink_step (k + 1) prev.1 prev.2)).1⟩
  let p : ∀ i, D.Node i := fun i ↦
    match i with
    | 0 => D.root
    | k + 1 => (buildTail k).1
  have hp_arc : ∀ i, D.arc (p i) (p (i + 1)) ∅ := by
    intro i
    cases i with
    | zero => exact harc₀
    | succ k =>
      exact (Classical.choose_spec (hsink_step (k + 1) (buildTail k).1 (buildTail k).2)).2
  have hbr : D.IsBranch p (fun _ ↦ ∅) := ⟨rfl, hp_arc⟩
  have hbad := hacc p (fun _ ↦ ∅) hbr
  change EmersonLei.buchi.Satisfies (fun _ ↦ ∅) at hbad
  rw [EmersonLei.satisfies_buchi_iff] at hbad
  have hempty : { i : ℕ | (0 : Fin 1) ∈ (∅ : Set (Fin 1)) } = ∅ := by simp
  rw [hempty] at hbad
  exact hbad Set.finite_empty

/-- **Standard alternating run-tree semantics:** at each depth `i` and state `q`, a run chooses
an initial and-state `Z₀ ∈ I` and a strategy `strat : ℕ → Q → E` whose edges are enabled on
every reachable pair `(i, q)`, and every infinite branch following `q_{i+1} ∈ tgt` is accepting
for `A.acc`. -/
structure AlternatingRun (A : UniversalObligationAutomaton T Q E n) (w : T.Word) where
  /-- Chosen initial and-state `Z₀ ∈ I`. -/
  initState : AndState Q
  /-- `initState` belongs to `A.initial`. -/
  init_mem : initState ∈ A.initial
  /-- Reachable states at depth `i`. -/
  reach : ℕ → Set Q
  /-- Base reachability contains `initState`. -/
  reach_zero : initState.states ⊆ reach 0
  /-- Chosen outgoing edge at each depth and state. -/
  strat : ℕ → Q → E
  /-- Every reachable `(i, q)` picks an edge leaving `q`. -/
  src_eq : ∀ i q, q ∈ reach i → A.src (strat i q) = q
  /-- Every reachable `(i, q)` satisfies its edge guard at `w i`. -/
  guard_sat : ∀ i q, q ∈ reach i → T.evalPred (A.guard (strat i q)) (w i)
  /-- Every reachable `(i, q)` satisfies its edge obligation at `(w i, w (i + 1))`. -/
  obl_sat : ∀ i q, q ∈ reach i → (A.obl (strat i q)).Satisfies (w i) (w (i + 1))
  /-- Reachability is closed under universal branching into `tgt`. -/
  reach_step : ∀ i q, q ∈ reach i → (A.tgt (strat i q)).states ⊆ reach (i + 1)
  /-- Every infinite branch starting from `initState` satisfies `A.acc`. -/
  branches_accept :
    ∀ qs : ℕ → Q,
      qs 0 ∈ initState.states →
      (∀ i, qs (i + 1) ∈ (A.tgt (strat i (qs i))).states) →
      A.acc.Satisfies (fun i ↦ { k : Fin n | strat i (qs i) ∈ A.accSet k })

/-- Language recognized under standard alternating run-tree semantics. -/
def languageAlt (A : UniversalObligationAutomaton T Q E n) :
    ωLanguage T.Valuation :=
  { w | Nonempty (A.AlternatingRun w) }

theorem mem_languageAlt_iff (A : UniversalObligationAutomaton T Q E n) (w : T.Word) :
    w ∈ A.languageAlt ↔ Nonempty (A.AlternatingRun w) := by rfl

/-- **Theorem 2 under standard alternating run-tree semantics:**
`ℒ_Alt(A) ⊆ ℒ_Alt(Â)` holds unconditionally. -/
theorem universal_alternating_fragment (A : UniversalObligationAutomaton T Q E n) :
    A.stripObligations.IsSymbolic ∧ A.languageAlt ≤ A.stripObligations.languageAlt := by
  refine ⟨stripObligations_isSymbolic A, ?_⟩
  intro w ⟨r⟩
  exact ⟨{
    initState := r.initState
    init_mem := r.init_mem
    reach := r.reach
    reach_zero := r.reach_zero
    strat := r.strat
    src_eq := r.src_eq
    guard_sat := r.guard_sat
    obl_sat := fun _ _ _ ↦ Obligation.satisfies_empty _ _
    reach_step := r.reach_step
    branches_accept := r.branches_accept
  }⟩

end UniversalObligationAutomaton

/-! ### Embedding Existential Branching into Universal Branching -/

namespace ObligationAutomaton

variable {T : Theory.{uS, uD, uV, uT, uP}} {Q : Type uQ} {E : Type uE} {n : ℕ}

/-- Canonical embedding of an existential-branching obligation automaton into a
universal-branching obligation automaton with singleton initial and target and-states. -/
@[expose] def toUniversal (A : ObligationAutomaton T Q E n) :
    UniversalObligationAutomaton T Q E n where
  src := A.src
  guard := A.guard
  obl := A.obl
  tgt e := AndState.singleton (A.tgt e)
  initial := AndState.singleton '' A.initial
  accSet := A.accSet
  acc := A.acc

/-- Existential-branching obligation automata embed with exact language preservation into
repaired existential-DAG universal-branching automata. -/
theorem languageExistentialDAG_toUniversal (A : ObligationAutomaton T Q E n) :
    A.toUniversal.languageExistentialDAG = A.language := by
  classical
  apply ωLanguage.mem_ext
  intro w
  rw [mem_language_iff]
  constructor
  · rintro ⟨D, hrun, hacc⟩
    have h0 : ∃ q : Q, D.label D.root = AndState.singleton q := by
      rcases D.root_init with ⟨q, _, hq⟩
      exact ⟨q, hq.symm⟩
    have hnext : ∀ (i : ℕ) (u : D.Node i),
        (∃ q : Q, D.label u = AndState.singleton q) →
        ∃ (v : D.Node (i + 1)) (f : Set (Fin n)),
          D.arc u v f ∧ ∃ q' : Q, D.label v = AndState.singleton q' := by
      intro i u hu
      rcases D.serial u with ⟨v, f, harc⟩
      refine ⟨v, f, harc, ?_⟩
      rcases hrun u v f harc with ⟨choose, _, hZ', _, _, _⟩
      rcases hu with ⟨q, hq⟩
      have hmem : q ∈ (D.label u).states := by
        rw [hq]
        exact AndState.mem_singleton_iff.mpr rfl
      refine ⟨A.tgt (choose q hmem), ?_⟩
      ext s
      rw [hZ']
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨q₁, hq₁, hs⟩
        have hqeq : q₁ = q := by rwa [hq, AndState.mem_singleton_iff] at hq₁
        subst hqeq
        exact hs
      · intro hs
        exact ⟨q, hmem, hs⟩
    let pickPath : (i : ℕ) → { u : D.Node i // ∃ q : Q, D.label u = AndState.singleton q } :=
      Nat.rec ⟨D.root, h0⟩ fun i prev ↦
        ⟨Classical.choose (hnext i prev.1 prev.2),
          (Classical.choose_spec (Classical.choose_spec (hnext i prev.1 prev.2))).2⟩
    let p : ∀ i, D.Node i := fun i ↦ (pickPath i).1
    let f : ℕ → Set (Fin n) :=
      fun i ↦ Classical.choose (Classical.choose_spec (hnext i (pickPath i).1 (pickPath i).2))
    have hbr : D.IsBranch p f := by
      refine ⟨rfl, fun i ↦ ?_⟩
      exact (Classical.choose_spec
        (Classical.choose_spec (hnext i (pickPath i).1 (pickPath i).2))).1
    have hstep : ∀ i, ∃ e : E,
        D.label (p i) = AndState.singleton (A.src e) ∧
        D.label (p (i + 1)) = AndState.singleton (A.tgt e) ∧
        f i = { k : Fin n | e ∈ A.accSet k } ∧
        T.evalPred (A.guard e) (w i) ∧
        (A.obl e).Satisfies (w i) (w (i + 1)) := by
      intro i
      rcases hrun (p i) (p (i + 1)) (f i) (hbr.2 i) with ⟨choose, hsrc, hZ', hf, hguard, hobl⟩
      rcases (pickPath i).2 with ⟨q, hq⟩
      have hmem : q ∈ (D.label (p i)).states := by
        change q ∈ (D.label (pickPath i).1).states
        rw [hq]
        exact AndState.mem_singleton_iff.mpr rfl
      let e := choose q hmem
      refine ⟨e, ?_, ?_, ?_, hguard q hmem, hobl q hmem⟩
      · change D.label (pickPath i).1 = _
        have hsrc_e : A.src e = q := hsrc q hmem
        rw [hq, hsrc_e]
      · ext s
        rw [hZ']
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨q₁, hq₁, hs⟩
          have hqeq : q₁ = q := by
            change q₁ ∈ (D.label (pickPath i).1).states at hq₁
            rwa [hq, AndState.mem_singleton_iff] at hq₁
          subst hqeq
          exact hs
        · intro hs
          exact ⟨q, hmem, hs⟩
      · rw [hf]
        ext k
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨q₁, hq₁, hk⟩
          have hqeq : q₁ = q := by
            change q₁ ∈ (D.label (pickPath i).1).states at hq₁
            rwa [hq, AndState.mem_singleton_iff] at hq₁
          subst hqeq
          exact hk
        · intro hk
          exact ⟨q, hmem, hk⟩
    choose ρ hρ using hstep
    refine ⟨ρ, (acceptingRun_iff _ _ _).mpr ⟨⟨?_, ?_, fun i ↦ (hρ i).2.2.2.1,
      fun i ↦ (hρ i).2.2.2.2⟩, ?_⟩⟩
    · rcases D.root_init with ⟨q₀, hq₀, hroot⟩
      have heq := (hρ 0).1
      change D.label D.root = AndState.singleton (A.src (ρ 0)) at heq
      rw [← hroot] at heq
      have hsrc0 : q₀ = A.src (ρ 0) := by
        have hm := Set.ext_iff.mp (congrArg AndState.states heq) q₀
        simpa [AndState.mem_singleton_iff] using hm.mp (AndState.mem_singleton_iff.mpr rfl)
      rwa [← hsrc0]
    · intro i
      have h1 := (hρ i).2.1
      have h2 := (hρ (i + 1)).1
      rw [h1] at h2
      have hm := Set.ext_iff.mp (congrArg AndState.states h2) (A.tgt (ρ i))
      simpa [AndState.mem_singleton_iff] using hm.mp (AndState.mem_singleton_iff.mpr rfl)
    · have hf_eq : f = A.accTrace ρ := by
        funext i
        rw [(hρ i).2.2.1]
        ext k
        exact (A.mem_accTrace_iff ρ i k).symm
      rw [← hf_eq]
      exact hacc p f hbr
  · rintro ⟨ρ, haccRun⟩
    rcases (acceptingRun_iff _ _ _).mp haccRun with ⟨hrun, hacc⟩
    let D : A.toUniversal.RunDAG := {
      Node := fun _ ↦ PUnit
      root := PUnit.unit
      label := fun {i} _ ↦ AndState.singleton (A.src (ρ i))
      root_init := ⟨A.src (ρ 0), hrun.init, rfl⟩
      arc := fun {i} _ _ f ↦ f = A.accTrace ρ i
      serial := fun {i} _ ↦ ⟨PUnit.unit, A.accTrace ρ i, rfl⟩
    }
    refine ⟨D, ?_, ?_⟩
    · intro i _ _ f harc
      subst harc
      refine ⟨fun _ _ ↦ ρ i, ?_, ?_, ?_, fun _ _ ↦ hrun.guard_sat i, fun _ _ ↦ hrun.obl_sat i⟩
      · intro q hq
        exact (AndState.mem_singleton_iff.mp hq).symm
      · ext s
        simp only [D, toUniversal, Set.mem_iUnion]
        constructor
        · intro hs
          exact ⟨A.src (ρ i), AndState.mem_singleton_iff.mpr rfl,
            by rwa [hrun.consecutive i]⟩
        · rintro ⟨_, _, hs⟩
          rwa [← hrun.consecutive i]
      · ext k
        simp only [D, toUniversal, mem_accTrace_iff, Set.mem_ofPred_eq]
        constructor
        · intro hk
          exact ⟨A.src (ρ i), AndState.mem_singleton_iff.mpr rfl, hk⟩
        · rintro ⟨_, _, hk⟩
          exact hk
    · intro p f hbr
      have hf : f = A.accTrace ρ := funext fun i ↦ hbr.2 i
      rw [hf]
      exact hacc

/-- Existential-branching obligation automata also embed with exact language preservation into
standard alternating run-tree universal-branching automata. -/
theorem languageAlt_toUniversal (A : ObligationAutomaton T Q E n) :
    A.toUniversal.languageAlt = A.language := by
  classical
  apply ωLanguage.mem_ext
  intro w
  rw [mem_language_iff]
  constructor
  · rintro ⟨r⟩
    rcases r.init_mem with ⟨q₀, hq₀, hinit⟩
    let stateSeq : ℕ → Q := Nat.rec q₀ fun i q ↦ A.tgt (r.strat i q)
    have hreach : ∀ i, stateSeq i ∈ r.reach i := by
      intro i
      induction i with
      | zero =>
        exact r.reach_zero (by rw [← hinit]; exact AndState.mem_singleton_iff.mpr rfl)
      | succ i ih =>
        exact r.reach_step i (stateSeq i) ih (AndState.mem_singleton_iff.mpr rfl)
    let ρ : ℕ → E := fun i ↦ r.strat i (stateSeq i)
    refine ⟨ρ, (acceptingRun_iff _ _ _).mpr ⟨⟨?_, ?_, fun i ↦ r.guard_sat i _ (hreach i),
      fun i ↦ r.obl_sat i _ (hreach i)⟩, ?_⟩⟩
    · have hsrc0 : A.src (ρ 0) = q₀ := r.src_eq 0 q₀ (hreach 0)
      rwa [hsrc0]
    · intro i
      exact (r.src_eq (i + 1) (stateSeq (i + 1)) (hreach (i + 1))).symm
    · have htrace : (fun i ↦ { k : Fin n | r.strat i (stateSeq i) ∈ A.accSet k }) =
          A.accTrace ρ := by
        funext i
        ext k
        exact (A.mem_accTrace_iff ρ i k).symm
      rw [← htrace]
      exact r.branches_accept stateSeq (by rw [← hinit]; exact AndState.mem_singleton_iff.mpr rfl)
        (fun i ↦ AndState.mem_singleton_iff.mpr rfl)
  · rintro ⟨ρ, haccRun⟩
    rcases (acceptingRun_iff _ _ _).mp haccRun with ⟨hrun, hacc⟩
    refine ⟨{
      initState := AndState.singleton (A.src (ρ 0))
      init_mem := ⟨A.src (ρ 0), hrun.init, rfl⟩
      reach := fun i ↦ {A.src (ρ i)}
      reach_zero := by
        intro q hq
        exact Set.mem_singleton_iff.mpr (AndState.mem_singleton_iff.mp hq)
      strat := fun i _ ↦ ρ i
      src_eq := fun i q hq ↦ (Set.mem_singleton_iff.mp hq).symm
      guard_sat := fun i _ _ ↦ hrun.guard_sat i
      obl_sat := fun i _ _ ↦ hrun.obl_sat i
      reach_step := fun i _ _ ↦ by
        intro s hs
        have hst : s = A.tgt (ρ i) := AndState.mem_singleton_iff.mp hs
        rw [hst, hrun.consecutive i]
        exact Set.mem_singleton _
      branches_accept := fun _ _ _ ↦ by
        have htrace : (fun i ↦ { k : Fin n | ρ i ∈ A.accSet k }) = A.accTrace ρ := by
          funext i
          ext k
          exact (A.mem_accTrace_iff ρ i k).symm
        change A.acc.Satisfies (fun i ↦ { k : Fin n | ρ i ∈ A.accSet k })
        rw [htrace]
        exact hacc
    }⟩

end ObligationAutomaton

end Papers.arxiv_2512_02873
