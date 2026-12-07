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

public import Papers.arxiv_2512_02873.Expressiveness

/-!
# Negative Obligations and Appendix A Conjectures

This module formalizes Appendix A (`\label{apx:nobl}`, `main.tex:1391-1458`) of Luca Di Stefano,
*Symbolic ω-automata with obligations* (`arXiv:2512.02873`), including full proofs of both
conjectures stated at `main.tex:1425` and the single-variable complement automaton of Figure 5.

## Main definitions

- `NegObligation`: sets of inequality constraints `x ⊈ t` (`main.tex:1400-1410`), with union
  and satisfaction semantics `NegObligation.Satisfies`.
- `NegObligationAutomaton`: obligation automata extended with negative obligations on edges,
  with product `prod` (`main.tex:1418-1424`) and obligation stripping `stripObligations`.
- `negOblIncrementingComplAutomaton`: the 2-state single-variable Büchi negative-obligation
  automaton of Figure 5 (`\label{fig:nobl}`, `main.tex:1446-1458`).

## Main results

- `NegObligationAutomaton.language_prod_eq_inf` (proves the Appendix A conjecture extending
  Theorem 1 / `\label{thm:intersect}`, generalized to arbitrary Emerson-Lei acceptance):
  `ℒ(A₁ ⊗ A₂) = ℒ(A₁) ∩ ℒ(A₂)`.
- `NegObligationAutomaton.thm_fragment` (proves the Appendix A conjecture extending
  Theorem 2 / `\label{thm:fragment}`): `Â` is symbolic and `ℒ(A) ⊆ ℒ(Â)`.
- `negOblIncrementingComplAutomaton_language` (Figure 5, `main.tex:1427-1444`):
  `ℒ(negOblIncrementingComplAutomaton) = incrementingLangᶜ` without auxiliary variables.
-/

public section

namespace Papers.arxiv_2512_02873

open Cslib Cslib.Automata Filter

universe uS uD uV uT uP uQ uE uQ₁ uE₁ uQ₂ uE₂

/-! ### Negative Obligations (`main.tex:1400-1410`) -/

/-- A negative obligation `ō` modulo a theory `T` is a set of pairs `(x, t)` enforcing
inequality constraints `x ≠ ⟦t⟧ v` on the next valuation (`main.tex:1401-1410`). -/
@[ext]
structure NegObligation (T : Theory.{uS, uD, uV, uT, uP}) where
  /-- Set of variable-term inequality pairs `x ⊈ t`. -/
  pairs : Set (Sigma fun x : T.Var ↦ T.Term (T.varSort x))

namespace NegObligation

variable {T : Theory.{uS, uD, uV, uT, uP}}

/-- The empty negative obligation `∅`, placing no inequality constraints. -/
def empty : NegObligation T where
  pairs := ∅

/-- A singleton negative obligation `{x ⊈ t}`. -/
def singleton (x : T.Var) (t : T.Term (T.varSort x)) : NegObligation T where
  pairs := {⟨x, t⟩}

/-- Union `ō₁ ∪ ō₂` of two negative obligations (`main.tex:1418-1424`). -/
def union (no₁ no₂ : NegObligation T) : NegObligation T where
  pairs := no₁.pairs ∪ no₂.pairs

/-- Satisfaction `v' ⊨ ⟦ō⟧ v`: for every `(x, t) ∈ ō`, `v' x ≠ ⟦t⟧ v`. -/
def Satisfies (no : NegObligation T) (v v' : T.Valuation) : Prop :=
  ∀ x t, ⟨x, t⟩ ∈ no.pairs → v' x ≠ T.evalTerm t v

theorem satisfies_iff (no : NegObligation T) (v v' : T.Valuation) :
    no.Satisfies v v' ↔ ∀ x t, ⟨x, t⟩ ∈ no.pairs → v' x ≠ T.evalTerm t v := Iff.rfl

@[simp]
theorem satisfies_empty (v v' : T.Valuation) :
    (empty : NegObligation T).Satisfies v v' := by
  intro x t h
  exact False.elim h

theorem satisfies_singleton (x : T.Var) (t : T.Term (T.varSort x)) (v v' : T.Valuation) :
    (singleton x t).Satisfies v v' ↔ v' x ≠ T.evalTerm t v := by
  constructor
  · intro h
    exact h x t (Set.mem_singleton _)
  · intro h y u hu
    have heq : (⟨y, u⟩ : Sigma fun z : T.Var ↦ T.Term (T.varSort z)) = ⟨x, t⟩ :=
      Set.mem_singleton_iff.mp hu
    cases heq
    exact h

theorem satisfies_union (no₁ no₂ : NegObligation T) (v v' : T.Valuation) :
    (no₁.union no₂).Satisfies v v' ↔ no₁.Satisfies v v' ∧ no₂.Satisfies v v' := by
  constructor
  · intro h
    exact ⟨fun x t hx ↦ h x t (Or.inl hx), fun x t hx ↦ h x t (Or.inr hx)⟩
  · rintro ⟨h₁, h₂⟩ x t (hx | hx)
    · exact h₁ x t hx
    · exact h₂ x t hx

end NegObligation

/-! ### Negative-Obligation Automata (`main.tex:1412-1425`) -/

/-- An obligation automaton extended with negative obligations `ō` on edges
(`main.tex:1400-1425`). -/
structure NegObligationAutomaton (T : Theory.{uS, uD, uV, uT, uP})
    (Q : Type uQ) (E : Type uE) (n : ℕ) extends ObligationAutomaton T Q E n where
  /-- Negative obligation `ō` attached to each edge. -/
  negObl : E → NegObligation T

namespace NegObligationAutomaton

variable {T : Theory.{uS, uD, uV, uT, uP}} {Q : Type uQ} {E : Type uE} {n : ℕ}
variable {Q₁ : Type uQ₁} {E₁ : Type uE₁} {n₁ : ℕ}
variable {Q₂ : Type uQ₂} {E₂ : Type uE₂} {n₂ : ℕ}

/-- A negative-obligation automaton is symbolic iff every edge carries empty positive and
negative obligations. -/
def IsSymbolic (A : NegObligationAutomaton T Q E n) : Prop :=
  A.toObligationAutomaton.IsSymbolic ∧ ∀ e : E, A.negObl e = NegObligation.empty

/-- A run of a negative-obligation automaton satisfies the base obligation-automaton run
conditions together with `v_{i+1} ⊨ ⟦ōᵢ⟧ vᵢ` at every step (`main.tex:1412-1417`). -/
def Run (A : NegObligationAutomaton T Q E n) (w : T.Word) (ρ : ℕ → E) : Prop :=
  A.toObligationAutomaton.Run w ρ ∧
    ∀ i : ℕ, (A.negObl (ρ i)).Satisfies (w i) (w (i + 1))

theorem run_iff (A : NegObligationAutomaton T Q E n) (w : T.Word) (ρ : ℕ → E) :
    A.Run w ρ ↔ A.toObligationAutomaton.Run w ρ ∧
      ∀ i : ℕ, (A.negObl (ρ i)).Satisfies (w i) (w (i + 1)) := by rfl

/-- An accepting run of a negative-obligation automaton. -/
def AcceptingRun (A : NegObligationAutomaton T Q E n) (w : T.Word) (ρ : ℕ → E) : Prop :=
  A.Run w ρ ∧ A.toObligationAutomaton.acc.Satisfies (A.toObligationAutomaton.accTrace ρ)

theorem acceptingRun_iff (A : NegObligationAutomaton T Q E n) (w : T.Word) (ρ : ℕ → E) :
    A.AcceptingRun w ρ ↔
      A.Run w ρ ∧ A.toObligationAutomaton.acc.Satisfies (A.toObligationAutomaton.accTrace ρ) := by
  rfl

/-- Integration with `Cslib.Automata.ωAcceptor`. -/
instance instOmegaAcceptor :
    ωAcceptor (NegObligationAutomaton T Q E n) T.Valuation where
  Accepts A w := ∃ ρ, A.AcceptingRun w ρ

/-- The ω-language recognized by `A`. -/
abbrev language (A : NegObligationAutomaton T Q E n) : ωLanguage T.Valuation :=
  ωAcceptor.language A

theorem mem_language_iff (A : NegObligationAutomaton T Q E n) (w : T.Word) :
    w ∈ A.language ↔ ∃ ρ, A.AcceptingRun w ρ := by rfl

/-- Product `A₁ ⊗ A₂` of negative-obligation automata (`main.tex:1418-1424`), taking the union
`ō₁ ∪ ō₂` of negative obligations on product edges. -/
@[expose] noncomputable def prod
    (A₁ : NegObligationAutomaton T Q₁ E₁ n₁)
    (A₂ : NegObligationAutomaton T Q₂ E₂ n₂) :
    NegObligationAutomaton T (Q₁ × Q₂) (E₁ × E₂) (n₁ + n₂) where
  toObligationAutomaton := A₁.toObligationAutomaton.prod A₂.toObligationAutomaton
  negObl e := (A₁.negObl e.1).union (A₂.negObl e.2)

/-- Stripping both positive and negative obligations from `A`. -/
@[expose] def stripObligations (A : NegObligationAutomaton T Q E n) :
    NegObligationAutomaton T Q E n where
  toObligationAutomaton := A.toObligationAutomaton.stripObligations
  negObl _ := NegObligation.empty

/-- **Appendix A Conjecture 1 (`main.tex:1425`, extending Theorem 1 / `\label{thm:intersect}`,
generalized to arbitrary Emerson-Lei acceptance):** `ℒ(A₁ ⊗ A₂) = ℒ(A₁) ∩ ℒ(A₂)` for
negative-obligation automata. -/
theorem language_prod_eq_inf
    (A₁ : NegObligationAutomaton T Q₁ E₁ n₁)
    (A₂ : NegObligationAutomaton T Q₂ E₂ n₂) :
    (A₁.prod A₂).language = A₁.language ⊓ A₂.language := by
  apply ωLanguage.mem_ext
  intro w
  rw [ωLanguage.mem_inf, mem_language_iff, mem_language_iff, mem_language_iff]
  constructor
  · rintro ⟨ρ, haccRun⟩
    rcases (acceptingRun_iff _ _ _).mp haccRun with ⟨hrun, hacc⟩
    rcases (run_iff _ _ _).mp hrun with ⟨hbase, hneg⟩
    have hruns := (ObligationAutomaton.run_prod_iff
      A₁.toObligationAutomaton A₂.toObligationAutomaton w ρ).mp hbase
    have haccs := (ObligationAutomaton.acc_prod_iff
      A₁.toObligationAutomaton A₂.toObligationAutomaton ρ).mp hacc
    have hneg1 : ∀ i, (A₁.negObl (ρ i).1).Satisfies (w i) (w (i + 1)) := fun i ↦
      ((NegObligation.satisfies_union _ _ _ _).mp (hneg i)).1
    have hneg2 : ∀ i, (A₂.negObl (ρ i).2).Satisfies (w i) (w (i + 1)) := fun i ↦
      ((NegObligation.satisfies_union _ _ _ _).mp (hneg i)).2
    exact ⟨⟨fun i ↦ (ρ i).1, (acceptingRun_iff _ _ _).mpr
        ⟨(run_iff _ _ _).mpr ⟨hruns.1, hneg1⟩, haccs.1⟩⟩,
      ⟨fun i ↦ (ρ i).2, (acceptingRun_iff _ _ _).mpr
        ⟨(run_iff _ _ _).mpr ⟨hruns.2, hneg2⟩, haccs.2⟩⟩⟩
  · rintro ⟨⟨ρ₁, haccRun₁⟩, ⟨ρ₂, haccRun₂⟩⟩
    rcases (acceptingRun_iff _ _ _).mp haccRun₁ with ⟨hrun₁, hacc₁⟩
    rcases (acceptingRun_iff _ _ _).mp haccRun₂ with ⟨hrun₂, hacc₂⟩
    rcases (run_iff _ _ _).mp hrun₁ with ⟨hbase₁, hneg₁⟩
    rcases (run_iff _ _ _).mp hrun₂ with ⟨hbase₂, hneg₂⟩
    refine ⟨fun i ↦ (ρ₁ i, ρ₂ i), (acceptingRun_iff _ _ _).mpr ⟨(run_iff _ _ _).mpr ⟨?_, ?_⟩, ?_⟩⟩
    · exact (ObligationAutomaton.run_prod_iff A₁.toObligationAutomaton
        A₂.toObligationAutomaton w (fun i ↦ (ρ₁ i, ρ₂ i))).mpr ⟨hbase₁, hbase₂⟩
    · intro i
      exact (NegObligation.satisfies_union _ _ _ _).mpr ⟨hneg₁ i, hneg₂ i⟩
    · exact (ObligationAutomaton.acc_prod_iff A₁.toObligationAutomaton
        A₂.toObligationAutomaton (fun i ↦ (ρ₁ i, ρ₂ i))).mpr ⟨hacc₁, hacc₂⟩

/-- **Appendix A Conjecture 2 (`main.tex:1425`, extending Theorem 2 / `\label{thm:fragment}`):**
Stripping all positive and negative obligations yields a symbolic ω-automaton over the same
theory with `ℒ(A) ⊆ ℒ(Â)`. -/
theorem thm_fragment (A : NegObligationAutomaton T Q E n) :
    A.stripObligations.IsSymbolic ∧ A.language ≤ A.stripObligations.language := by
  refine ⟨⟨ObligationAutomaton.stripObligations_isSymbolic A.toObligationAutomaton,
    fun _ ↦ rfl⟩, ?_⟩
  intro w hw
  rcases (mem_language_iff _ _).mp hw with ⟨ρ, haccRun⟩
  rcases (acceptingRun_iff _ _ _).mp haccRun with ⟨hrun, hacc⟩
  rcases (run_iff _ _ _).mp hrun with ⟨hbase, _⟩
  refine (mem_language_iff _ _).mpr
    ⟨ρ, (acceptingRun_iff _ _ _).mpr ⟨(run_iff _ _ _).mpr ⟨?_, ?_⟩, ?_⟩⟩
  · exact ⟨hbase.init, hbase.consecutive, hbase.guard_sat,
      fun _ ↦ Obligation.satisfies_empty _ _⟩
  · intro _
    exact NegObligation.satisfies_empty _ _
  · have htrace : A.stripObligations.toObligationAutomaton.accTrace ρ =
        A.toObligationAutomaton.accTrace ρ := by
      funext i; ext k
      rw [ObligationAutomaton.mem_accTrace_iff, ObligationAutomaton.mem_accTrace_iff]
      rfl
    rw [htrace]
    exact hacc

end NegObligationAutomaton

/-! ### Figure 5 (`\label{fig:nobl}`, `main.tex:1427-1458`): Complement Without Extra Variables -/

/-- The 2-state single-variable Büchi negative-obligation automaton of Figure 5
(`\label{fig:nobl}`, `main.tex:1446-1458`) over `x` alone:
- edge `0`: `q₀ --(true, {x ↦ x+1}, ∅)--> q₀`
- edge `1`: `q₀ --(true, ε, {x ⊈ x+1})--> q₁`
- edge `2`: `q₁ --(true, ε, ∅)--> q₁` (accepting). -/
noncomputable def negOblIncrementingComplAutomaton :
    NegObligationAutomaton (liaTheory Unit) Bool (Fin 3) 1 where
  src
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => false
    | ⟨2, _⟩ => true
  tgt
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => true
    | ⟨2, _⟩ => true
  guard _ := (liaTheory Unit).topPred
  obl
    | ⟨0, _⟩ => Obligation.singleton () (liaAdd (liaVar ()) (liaConst 1))
    | ⟨1, _⟩ => Obligation.empty
    | ⟨2, _⟩ => Obligation.empty
  negObl
    | ⟨0, _⟩ => NegObligation.empty
    | ⟨1, _⟩ => NegObligation.singleton () (liaAdd (liaVar ()) (liaConst 1))
    | ⟨2, _⟩ => NegObligation.empty
  initial := {false}
  accSet _ := {2}
  acc := EmersonLei.buchi

/-- **Characterization of Figure 5 (`main.tex:1427-1444`):** `negOblIncrementingComplAutomaton`
directly recognizes `incrementingLangᶜ` over the single variable `x` (no auxiliary variable). -/
theorem negOblIncrementingComplAutomaton_language :
    negOblIncrementingComplAutomaton.language = incrementingLangᶜ := by
  classical
  apply ωLanguage.mem_ext
  intro w
  rw [NegObligationAutomaton.mem_language_iff, ωLanguage.mem_compl, mem_incrementingLang_iff_step]
  constructor
  · rintro ⟨ρ, haccRun⟩ hstep
    rcases (NegObligationAutomaton.acceptingRun_iff _ _ _).mp haccRun with ⟨hrun, hacc⟩
    rcases (NegObligationAutomaton.run_iff _ _ _).mp hrun with ⟨hbase, hneg⟩
    have hinf : { i : ℕ | (0 : Fin 1) ∈
        negOblIncrementingComplAutomaton.toObligationAutomaton.accTrace ρ i }.Infinite :=
      (EmersonLei.satisfies_buchi_iff _).mp hacc
    -- By induction, `ρ i = 0` for all `i` (edge `1` is blocked by `hstep`, edge `2` unreachable).
    have hall0 : ∀ i : ℕ, ρ i = 0 := by
      intro i
      induction i with
      | zero =>
        have hi := hbase.init
        cases h : ρ 0 with
        | mk val hlt =>
          match val, hlt with
          | 0, _ => rfl
          | 1, _ =>
            have hne := hneg 0
            rw [h] at hne
            change (NegObligation.singleton (T := liaTheory Unit) ()
              (liaAdd (liaVar ()) (liaConst 1))).Satisfies (w 0) (w 1) at hne
            rw [NegObligation.satisfies_singleton, evalTerm_liaAdd, evalTerm_liaVar,
              evalTerm_liaConst] at hne
            exact False.elim (hne (hstep 0))
          | 2, _ => rw [h] at hi; simp [negOblIncrementingComplAutomaton] at hi
      | succ i ih =>
        have hc := hbase.consecutive i
        rw [ih] at hc
        cases h : ρ (i + 1) with
        | mk val hlt =>
          match val, hlt with
          | 0, _ => rfl
          | 1, _ =>
            have hne := hneg (i + 1)
            rw [h] at hne
            change (NegObligation.singleton (T := liaTheory Unit) ()
              (liaAdd (liaVar ()) (liaConst 1))).Satisfies (w (i + 1)) (w (i + 2)) at hne
            rw [NegObligation.satisfies_singleton, evalTerm_liaAdd, evalTerm_liaVar,
              evalTerm_liaConst] at hne
            exact False.elim (hne (hstep (i + 1)))
          | 2, _ => rw [h] at hc; simp [negOblIncrementingComplAutomaton] at hc
    rcases hinf.nonempty with ⟨i, hi⟩
    rw [Set.mem_ofPred_eq, ObligationAutomaton.mem_accTrace_iff, hall0 i] at hi
    simp [negOblIncrementingComplAutomaton] at hi
  · intro hnot
    push Not at hnot
    let k := Nat.find hnot
    have hk_ne : w (k + 1) () ≠ w k () + 1 := Nat.find_spec hnot
    have hk_min : ∀ j < k, w (j + 1) () = w j () + 1 := by
      intro j hj
      by_contra hne
      exact Nat.find_min hnot hj hne
    let ρ : ℕ → Fin 3 := fun i ↦
      if i < k then 0
      else if i = k then 1
      else 2
    have hρ_lt : ∀ {i}, i < k → ρ i = 0 := by
      intro i hi; simp only [ρ, hi, ↓reduceIte]
    have hρ_eq : ρ k = 1 := by
      have hnot : ¬ k < k := lt_irrefl k
      simp only [ρ, hnot, ↓reduceIte]
    have hρ_gt : ∀ {i}, k < i → ρ i = 2 := by
      intro i hi
      have h1 : ¬ i < k := by omega
      have h2 : i ≠ k := by omega
      simp only [ρ, h1, h2, ↓reduceIte]
    refine ⟨ρ, (NegObligationAutomaton.acceptingRun_iff _ _ _).mpr
      ⟨(NegObligationAutomaton.run_iff _ _ _).mpr ⟨?_, ?_⟩, ?_⟩⟩
    · refine ⟨?_, ?_, fun _ ↦ (liaTheory Unit).evalPred_top _, ?_⟩
      · by_cases hk0 : 0 < k
        · rw [hρ_lt hk0]; exact Set.mem_singleton _
        · have heq : 0 = k := by omega
          rw [heq, hρ_eq]; exact Set.mem_singleton _
      · intro i
        by_cases hlt : i < k
        · rw [hρ_lt hlt]
          by_cases hlt1 : i + 1 < k
          · rw [hρ_lt hlt1]; rfl
          · have heq1 : i + 1 = k := by omega
            rw [heq1, hρ_eq]; rfl
        · by_cases heq : i = k
          · rw [heq, hρ_eq, hρ_gt (by omega)]; rfl
          · rw [hρ_gt (by omega), hρ_gt (by omega)]; rfl
      · intro i
        by_cases hlt : i < k
        · rw [hρ_lt hlt]
          change (Obligation.singleton (T := liaTheory Unit) ()
            (liaAdd (liaVar ()) (liaConst 1))).Satisfies (w i) (w (i + 1))
          rw [Obligation.satisfies_singleton, evalTerm_liaAdd, evalTerm_liaVar, evalTerm_liaConst]
          exact hk_min i hlt
        · by_cases heq : i = k
          · rw [heq, hρ_eq]; exact Obligation.satisfies_empty _ _
          · rw [hρ_gt (by omega)]; exact Obligation.satisfies_empty _ _
    · intro i
      by_cases hlt : i < k
      · rw [hρ_lt hlt]; exact NegObligation.satisfies_empty _ _
      · by_cases heq : i = k
        · rw [heq, hρ_eq]
          change (NegObligation.singleton (T := liaTheory Unit) ()
            (liaAdd (liaVar ()) (liaConst 1))).Satisfies (w k) (w (k + 1))
          rw [NegObligation.satisfies_singleton, evalTerm_liaAdd, evalTerm_liaVar,
            evalTerm_liaConst]
          exact hk_ne
        · rw [hρ_gt (by omega)]; exact NegObligation.satisfies_empty _ _
    · change EmersonLei.buchi.Satisfies
        (negOblIncrementingComplAutomaton.toObligationAutomaton.accTrace ρ)
      rw [EmersonLei.satisfies_buchi_iff, ← Nat.frequently_atTop_iff_infinite,
        Filter.frequently_atTop]
      intro N
      refine ⟨max N (k + 1), le_max_left _ _, ?_⟩
      rw [ObligationAutomaton.mem_accTrace_iff, hρ_gt (by omega)]
      exact Set.mem_singleton _

end Papers.arxiv_2512_02873
