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

public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Papers.arxiv_2512_02873.Operations

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
# Expressiveness Beyond ω-Regular Languages and Section 2 Examples

This module formalizes Theorem 3 (`\label{thm:finite}`, `main.tex:523-574`) and all concrete
automata examples from Section 2 (`main.tex:529-753`) of Luca Di Stefano, *Symbolic ω-automata
with obligations* (`arXiv:2512.02873`).

## Main definitions

- `liaLang` / `liaTheory`: Linear Integer Arithmetic (LIA) constructed as a genuine Mathlib
  `FirstOrder.Language` with its standard `ℤ`-structure via `Theory.ofFirstOrder`.
- `incrementingLang`: the counter language `ℒ = { v₀ v₁ … | ∀ i, vᵢ(x) = v₀(x) + i }`.
- `incrementingAutomaton`: the 1-state finite Büchi obligation automaton (Figure 1b)
  recognizing `incrementingLang`.
- `infiniteCounterAutomaton`: the infinite-state symbolic co-Büchi automaton (Figure 1a)
  recognizing `incrementingLang`.
- `incrementingComplAutomaton`: the 3-state BOA with auxiliary variable `y` (Figure 1c)
  whose `x`-projection recognizes `incrementingLangᶜ`.
- `nonceLang`, `nonceComplAutomaton`, `nonceBranchAccepts`: the non-repeating-values language
  `𝒩once_x`, its 3-state complement BOA (Figure 2a), and the universal branching execution tree
  characterizing `𝒩once_x` (Figure 2b / Figure 6).

## Main results

- `incrementingAutomaton_language`: `ℒ(incrementingAutomaton) = incrementingLang`.
- `no_finite_symbolic_recognizes_incrementing`: no finite-state symbolic ω-automaton (under any
  Emerson-Lei acceptance condition) recognizes `incrementingLang`.
- `no_finite_symbolic_alt_recognizes_incrementing`: even finite-state alternating symbolic
  ω-automata cannot recognize `incrementingLang`.
- `incrementingLang_not_omegaRegular`: `¬ Cslib.ωLanguage.IsRegular incrementingLang`.
- `thm_finite` (Theorem 3 / `\label{thm:finite}`): there exists a finite obligation automaton
  recognizing a non-ω-regular language captured by no finite symbolic ω-automaton.
- `incrementingComplAutomaton_proj_language` and `nonceComplAutomaton_proj_language`: exact
  `x`-projection language characterizations for Figures 1c and 2a.
- `nonceUniversalTree_iff_injective`: universal-branching characterization of `𝒩once_x`
  (Figures 2b and 6).
-/

public section

namespace Papers.arxiv_2512_02873

open Cslib Cslib.Automata Filter

/-! ### Linear Integer Arithmetic via `FirstOrder.Language` -/

/-- First-order signature for Linear Integer Arithmetic (integer constants, unary negation,
binary addition, and strict order `<`). -/
@[expose] def liaLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => ℤ
    | 1 => Unit
    | 2 => Unit
    | _ => PEmpty
  Relations
    | 2 => Unit
    | _ => PEmpty

/-- Standard `ℤ`-structure for `liaLang`. -/
instance instLIAStructureInt : liaLang.Structure ℤ where
  funMap {n} f v :=
    match n, f, v with
    | 0, c, _ => c
    | 1, _, v => - v 0
    | 2, _, v => v 0 + v 1
    | _ + 3, f, _ => PEmpty.elim f
  RelMap {n} r v :=
    match n, r, v with
    | 2, _, v => v 0 < v 1
    | 0, r, _ => PEmpty.elim r
    | 1, r, _ => PEmpty.elim r
    | _ + 3, r, _ => PEmpty.elim r

/-- Linear Integer Arithmetic modulo variable type `V`, constructed via `Theory.ofFirstOrder`. -/
abbrev liaTheory (V : Type) : Theory.{0, 0, 0, 0, 0} :=
  Theory.ofFirstOrder liaLang ℤ V

/-- Variable term in `liaTheory V`. -/
def liaVar {V : Type} (x : V) : (liaTheory V).Term PUnit.unit :=
  FirstOrder.Language.Term.var x

/-- Integer constant term in `liaTheory V`. -/
def liaConst {V : Type} (c : ℤ) : (liaTheory V).Term PUnit.unit :=
  FirstOrder.Language.Term.func (l := 0) c Fin.elim0

/-- Addition term `t₁ + t₂` in `liaTheory V`. -/
def liaAdd {V : Type} (t₁ t₂ : (liaTheory V).Term PUnit.unit) :
    (liaTheory V).Term PUnit.unit :=
  FirstOrder.Language.Term.func (l := 2) () ![t₁, t₂]

/-- Equality predicate `t₁ = t₂` in `liaTheory V`. -/
def liaEq {V : Type} (t₁ t₂ : (liaTheory V).Term PUnit.unit) : (liaTheory V).Pred :=
  (liaTheory V).eqTerm t₁ t₂

/-- Disequality predicate `t₁ ≠ t₂` in `liaTheory V`. -/
def liaNe {V : Type} (t₁ t₂ : (liaTheory V).Term PUnit.unit) : (liaTheory V).Pred :=
  FirstOrder.Language.BoundedFormula.not (liaEq t₁ t₂)

theorem evalTerm_liaVar {V : Type} (x : V) (v : (liaTheory V).Valuation) :
    ((liaTheory V).evalTerm (liaVar x) v : ℤ) = (v x : ℤ) := by
  rfl

theorem evalTerm_liaConst {V : Type} (c : ℤ) (v : (liaTheory V).Valuation) :
    ((liaTheory V).evalTerm (liaConst c) v : ℤ) = c := by
  rfl

theorem evalTerm_liaAdd {V : Type} (t₁ t₂ : (liaTheory V).Term PUnit.unit)
    (v : (liaTheory V).Valuation) :
    ((liaTheory V).evalTerm (liaAdd t₁ t₂) v : ℤ) =
      ((liaTheory V).evalTerm t₁ v : ℤ) + ((liaTheory V).evalTerm t₂ v : ℤ) := by
  rfl

theorem evalPred_liaEq {V : Type} (t₁ t₂ : (liaTheory V).Term PUnit.unit)
    (v : (liaTheory V).Valuation) :
    (liaTheory V).evalPred (liaEq t₁ t₂) v ↔
      ((liaTheory V).evalTerm t₁ v : ℤ) = ((liaTheory V).evalTerm t₂ v : ℤ) :=
  (liaTheory V).evalPred_eqTerm t₁ t₂ v

theorem evalPred_liaNe {V : Type} (t₁ t₂ : (liaTheory V).Term PUnit.unit)
    (v : (liaTheory V).Valuation) :
    (liaTheory V).evalPred (liaNe t₁ t₂) v ↔
      ((liaTheory V).evalTerm t₁ v : ℤ) ≠ ((liaTheory V).evalTerm t₂ v : ℤ) := by
  change (FirstOrder.Language.Formula.not (liaEq t₁ t₂)).Realize v ↔ _
  rw [FirstOrder.Language.Formula.realize_not]
  exact not_congr (evalPred_liaEq t₁ t₂ v)

/-! ### Repeatedly-Incrementing Counter Language (`main.tex:531-535`) -/

/-- The language `ℒ` of valuation sequences over a single integer variable `x` where `x`
increments by `1` at every step: `vᵢ(x) = v₀(x) + i` (`main.tex:531-535`). -/
def incrementingLang : ωLanguage (liaTheory Unit).Valuation :=
  { w : (liaTheory Unit).Word | ∀ i : ℕ, (w i () : ℤ) = (w 0 () : ℤ) + (i : ℤ) }

theorem mem_incrementingLang_iff (w : (liaTheory Unit).Word) :
    w ∈ incrementingLang ↔ ∀ i : ℕ, (w i () : ℤ) = (w 0 () : ℤ) + (i : ℤ) := by rfl

/-- Stepwise characterization of `incrementingLang`: `vᵢ(x) = v₀(x) + i` for all `i` iff
`v_{i+1}(x) = vᵢ(x) + 1` for all `i`. -/
theorem mem_incrementingLang_iff_step (w : (liaTheory Unit).Word) :
    w ∈ incrementingLang ↔ ∀ i : ℕ, (w (i + 1) () : ℤ) = (w i () : ℤ) + 1 := by
  rw [mem_incrementingLang_iff]
  constructor
  · intro h i
    have h1 := h (i + 1)
    have h0 := h i
    push_cast at h1
    linarith
  · intro h i
    induction i with
    | zero => simp
    | succ i ih =>
      have hs := h i
      push_cast
      linarith

/-- The 1-state, 1-edge Büchi obligation automaton of Figure 1(b) (`\label{fig:sequence2}`,
`main.tex:604-612`) recognizing `incrementingLang`. -/
noncomputable def incrementingAutomaton :
    ObligationAutomaton (liaTheory Unit) Unit Unit 1 where
  src _ := ()
  tgt _ := ()
  guard _ := (liaTheory Unit).topPred
  obl _ := Obligation.singleton () (liaAdd (liaVar ()) (liaConst 1))
  initial := Set.univ
  accSet _ := Set.univ
  acc := EmersonLei.buchi

/-- `incrementingAutomaton` satisfies all standing non-emptiness hypotheses. -/
theorem incrementingAutomaton_standing :
    incrementingAutomaton.HasNonemptyAccSets ∧ incrementingAutomaton.initial.Nonempty := by
  refine ⟨(ObligationAutomaton.hasNonemptyAccSets_iff _).mpr fun _ ↦ ⟨(), trivial⟩, ⟨(), trivial⟩⟩

/-- **Proof of Figure 1(b) (`main.tex:554-573`):** `incrementingAutomaton` recognizes
`incrementingLang`. -/
theorem incrementingAutomaton_language :
    incrementingAutomaton.language = incrementingLang := by
  apply ωLanguage.mem_ext
  intro w
  rw [ObligationAutomaton.mem_language_iff, mem_incrementingLang_iff_step]
  constructor
  · rintro ⟨ρ, haccRun⟩
    have hrun := ((ObligationAutomaton.acceptingRun_iff _ _ _).mp haccRun).1
    intro i
    have ho := hrun.obl_sat i
    change (Obligation.singleton (T := liaTheory Unit) ()
      (liaAdd (liaVar ()) (liaConst 1))).Satisfies (w i) (w (i + 1)) at ho
    rw [Obligation.satisfies_singleton, evalTerm_liaAdd, evalTerm_liaVar, evalTerm_liaConst] at ho
    exact ho
  · intro hstep
    refine ⟨fun _ ↦ (), (ObligationAutomaton.acceptingRun_iff _ _ _).mpr ⟨?_, ?_⟩⟩
    · refine ⟨trivial, fun _ ↦ rfl, fun _ ↦ (liaTheory Unit).evalPred_top _, fun i ↦ ?_⟩
      change (Obligation.singleton (T := liaTheory Unit) ()
        (liaAdd (liaVar ()) (liaConst 1))).Satisfies (w i) (w (i + 1))
      rw [Obligation.satisfies_singleton, evalTerm_liaAdd, evalTerm_liaVar, evalTerm_liaConst]
      exact hstep i
    · change EmersonLei.buchi.Satisfies (incrementingAutomaton.accTrace (fun _ ↦ ()))
      rw [EmersonLei.satisfies_buchi_iff]
      have huniv : { i : ℕ | (0 : Fin 1) ∈ incrementingAutomaton.accTrace (fun _ ↦ ()) i } =
          Set.univ := by
        ext i
        rw [Set.mem_ofPred_eq, ObligationAutomaton.mem_accTrace_iff]
        simp [incrementingAutomaton]
      rw [huniv]
      exact Set.infinite_univ

/-! ### Impossibility for Finite Symbolic ω-Automata and Non-ω-Regularity -/

/-- Canonical word in `incrementingLang` starting at integer `k : ℤ`. -/
def incWord (k : ℤ) : (liaTheory Unit).Word :=
  ⟨fun i _ ↦ k + (i : ℤ)⟩

theorem incWord_mem_incrementingLang (k : ℤ) : incWord k ∈ incrementingLang := by
  rw [mem_incrementingLang_iff]
  intro i
  change k + (i : ℤ) = (k + (0 : ℤ)) + (i : ℤ)
  simp

/-- **Core impossibility lemma (existential branching):** No symbolic ω-automaton with a
finite state space `Q` (even with arbitrarily many edges and any Emerson-Lei acceptance
condition) can recognize `incrementingLang`. -/
theorem no_finite_symbolic_recognizes_incrementing
    {Q E : Type*} [Finite Q] {n : ℕ}
    (B : ObligationAutomaton (liaTheory Unit) Q E n)
    (hsym : B.IsSymbolic) :
    B.language ≠ incrementingLang := by
  intro heq
  have hmem : ∀ k : ℤ, ∃ ρ : ℕ → E, B.AcceptingRun (incWord k) ρ := by
    intro k
    have hk : incWord k ∈ B.language := heq.symm ▸ incWord_mem_incrementingLang k
    exact (ObligationAutomaton.mem_language_iff B _).mp hk
  choose ρ hρ using hmem
  -- Map each starting integer `k : ℤ` to the state reached after reading symbol `0`.
  obtain ⟨k₁, k₂, hne, hst⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℤ ↦ B.tgt (ρ k 0))
  -- Splice symbol 0 from `incWord k₁` with tail `i ≥ 1` from `incWord k₂`.
  let u : (liaTheory Unit).Word :=
    ⟨fun i ↦ if i = 0 then incWord k₁ 0 else incWord k₂ i⟩
  let σ : ℕ → E := fun i ↦ if i = 0 then ρ k₁ 0 else ρ k₂ i
  have hrun₁ := ((ObligationAutomaton.acceptingRun_iff _ _ _).mp (hρ k₁)).1
  have hrun₂ := ((ObligationAutomaton.acceptingRun_iff _ _ _).mp (hρ k₂)).1
  have hacc₂ := ((ObligationAutomaton.acceptingRun_iff _ _ _).mp (hρ k₂)).2
  have hrunσ : B.Run u σ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [σ] using hrun₁.init
    · intro i
      cases i with
      | zero =>
        simpa [σ, hst] using hrun₂.consecutive 0
      | succ i =>
        simpa [σ] using hrun₂.consecutive (i + 1)
    · intro i
      cases i with
      | zero => simpa [σ, u] using hrun₁.guard_sat 0
      | succ i => simpa [σ, u] using hrun₂.guard_sat (i + 1)
    · intro i
      rw [(ObligationAutomaton.isSymbolic_iff B).mp hsym (σ i)]
      exact Obligation.satisfies_empty _ _
  have haccσ : B.acc.Satisfies (B.accTrace σ) := by
    refine (EmersonLei.satisfies_congr_eventually B.acc ⟨1, ?_⟩).mpr hacc₂
    intro i hi
    have hne0 : i ≠ 0 := by omega
    ext k
    rw [ObligationAutomaton.mem_accTrace_iff, ObligationAutomaton.mem_accTrace_iff]
    simp [σ, hne0]
  have hu_mem : u ∈ incrementingLang := by
    rw [← heq, ObligationAutomaton.mem_language_iff]
    exact ⟨σ, (ObligationAutomaton.acceptingRun_iff _ _ _).mpr ⟨hrunσ, haccσ⟩⟩
  have hstep0 := (mem_incrementingLang_iff_step u).mp hu_mem 0
  change k₂ + (1 : ℤ) = (k₁ + (0 : ℤ)) + 1 at hstep0
  exact hne (by linarith)

/-- **Stronger impossibility lemma (alternating / universal branching):** Even finite-state
universal-branching symbolic ω-automata (under alternating run-tree semantics) cannot
recognize `incrementingLang`. -/
theorem no_finite_symbolic_alt_recognizes_incrementing
    {Q E : Type*} [Finite Q] {n : ℕ}
    (B : UniversalObligationAutomaton (liaTheory Unit) Q E n)
    (hsym : B.IsSymbolic) :
    B.languageAlt ≠ incrementingLang := by
  classical
  intro heq
  have hmem : ∀ k : ℤ, Nonempty (B.AlternatingRun (incWord k)) := by
    intro k
    have hk : incWord k ∈ B.languageAlt := heq.symm ▸ incWord_mem_incrementingLang k
    exact (UniversalObligationAutomaton.mem_languageAlt_iff B _).mp hk
  let r : (k : ℤ) → B.AlternatingRun (incWord k) := fun k ↦ Classical.choice (hmem k)
  let depth1 : ℤ → Set Q := fun k ↦
    ⋃ (q : Q) (_ : q ∈ (r k).initState.states), (B.tgt ((r k).strat 0 q)).states
  have : Finite (Set Q) := inferInstance
  obtain ⟨k₁, k₂, hne, hdepth⟩ := Finite.exists_ne_map_eq_of_infinite depth1
  let u : (liaTheory Unit).Word :=
    ⟨fun i ↦ if i = 0 then incWord k₁ 0 else incWord k₂ i⟩
  let reachU : ℕ → Set Q
    | 0 => (r k₁).initState.states
    | i + 1 => (r k₂).reach (i + 1)
  let stratU : ℕ → Q → E
    | 0, q => (r k₁).strat 0 q
    | i + 1, q => (r k₂).strat (i + 1) q
  have hdepth1_sub : depth1 k₁ ⊆ (r k₂).reach 1 := by
    rw [hdepth]
    intro s hs
    simp only [depth1, Set.mem_iUnion, exists_prop] at hs
    rcases hs with ⟨q, hq, hs⟩
    exact (r k₂).reach_step 0 q ((r k₂).reach_zero hq) hs
  have hrunU : B.AlternatingRun u := {
    initState := (r k₁).initState
    init_mem := (r k₁).init_mem
    reach := reachU
    reach_zero := Set.Subset.rfl
    strat := stratU
    src_eq := fun i q hq ↦ by
      cases i with
      | zero => exact (r k₁).src_eq 0 q ((r k₁).reach_zero hq)
      | succ i => exact (r k₂).src_eq (i + 1) q hq
    guard_sat := fun i q hq ↦ by
      cases i with
      | zero => simpa [u, stratU] using (r k₁).guard_sat 0 q ((r k₁).reach_zero hq)
      | succ i => simpa [u, stratU] using (r k₂).guard_sat (i + 1) q hq
    obl_sat := fun i q _ ↦ by
      rw [(UniversalObligationAutomaton.isSymbolic_iff B).mp hsym (stratU i q)]
      exact Obligation.satisfies_empty _ _
    reach_step := fun i q hq ↦ by
      cases i with
      | zero =>
        intro s hs
        refine hdepth1_sub ?_
        simp only [depth1, Set.mem_iUnion, exists_prop]
        exact ⟨q, hq, hs⟩
      | succ i => exact (r k₂).reach_step (i + 1) q hq
    branches_accept := fun qs hq0 hstep ↦ by
      have hq1_mem : qs 1 ∈ depth1 k₁ := by
        simp only [depth1, Set.mem_iUnion, exists_prop]
        exact ⟨qs 0, hq0, hstep 0⟩
      rw [hdepth] at hq1_mem
      simp only [depth1, Set.mem_iUnion, exists_prop] at hq1_mem
      rcases hq1_mem with ⟨q₀', hq₀', hstep0'⟩
      let qs' : ℕ → Q
        | 0 => q₀'
        | i + 1 => qs (i + 1)
      have hacc₂ := (r k₂).branches_accept qs' hq₀' (fun i ↦ by
        cases i with
        | zero => exact hstep0'
        | succ i => exact hstep (i + 1))
      refine (EmersonLei.satisfies_congr_eventually B.acc ⟨1, ?_⟩).mpr hacc₂
      intro i hi
      cases i with
      | zero => omega
      | succ j => rfl
  }
  have hu_mem : u ∈ incrementingLang := by
    rw [← heq, UniversalObligationAutomaton.mem_languageAlt_iff]
    exact ⟨hrunU⟩
  have hstep0 := (mem_incrementingLang_iff_step u).mp hu_mem 0
  change k₂ + (1 : ℤ) = (k₁ + (0 : ℤ)) + 1 at hstep0
  exact hne (by linarith)

/-- `incrementingLang` is not ω-regular in the sense of `Cslib.ωLanguage.IsRegular`
(`main.tex:552`). -/
theorem incrementingLang_not_omegaRegular :
    ¬ ωLanguage.IsRegular incrementingLang := by
  rw [ωLanguage.isRegular_iff.{0, 0}]
  rintro ⟨Q, hfin, na, hlang⟩
  have hmem : ∀ k : ℤ, ∃ ss : ωSequence Q, na.Run (incWord k) ss ∧
      ∃ᶠ i in atTop, ss i ∈ na.accept := by
    intro k
    have hk : incWord k ∈ ωAcceptor.language na := hlang.symm ▸ incWord_mem_incrementingLang k
    exact hk
  choose ss hrun hfreq using hmem
  obtain ⟨k₁, k₂, hne, hst⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℤ ↦ ss k 1)
  let u : (liaTheory Unit).Word :=
    ⟨fun i ↦ if i = 0 then incWord k₁ 0 else incWord k₂ i⟩
  let ssU : ωSequence Q := ⟨fun i ↦ if i = 0 then ss k₁ 0 else ss k₂ i⟩
  have hrunU : na.Run u ssU := by
    refine ⟨by simpa [ssU] using (hrun k₁).start, fun i ↦ ?_⟩
    cases i with
    | zero =>
      have ht := (hrun k₁).trans 0
      simpa [ssU, u, hst] using ht
    | succ i =>
      have ht := (hrun k₂).trans (i + 1)
      simpa [ssU, u] using ht
  have hfreqU : ∃ᶠ i in atTop, ssU i ∈ na.accept := by
    refine (Filter.frequently_congr (Filter.eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩)).mpr (hfreq k₂)
    have hne0 : i ≠ 0 := by omega
    simp [ssU, hne0]
  have hu_mem : u ∈ incrementingLang := by
    rw [← hlang]
    exact ⟨ssU, hrunU, hfreqU⟩
  have hstep0 := (mem_incrementingLang_iff_step u).mp hu_mem 0
  change k₂ + (1 : ℤ) = (k₁ + (0 : ℤ)) + 1 at hstep0
  exact hne (by linarith)

/-- **Theorem 3 (`\label{thm:finite}`, `main.tex:523-526`):** There exists a finite obligation
automaton `A` (satisfying all standing non-emptiness hypotheses) recognizing a language for
which no finite symbolic ω-automaton (existential or alternating) exists, and which is not
ω-regular. -/
theorem thm_finite :
    ∃ (Q E : Type) (_ : Finite Q) (_ : Finite E) (n : ℕ)
      (A : ObligationAutomaton (liaTheory Unit) Q E n),
      A.HasNonemptyAccSets ∧ A.initial.Nonempty ∧
      (∀ (Q' E' : Type) [Finite Q'] (n' : ℕ)
        (B : ObligationAutomaton (liaTheory Unit) Q' E' n'),
        B.IsSymbolic → B.language ≠ A.language) ∧
      (∀ (Q' E' : Type) [Finite Q'] (n' : ℕ)
        (B : UniversalObligationAutomaton (liaTheory Unit) Q' E' n'),
        B.IsSymbolic → B.languageAlt ≠ A.language) ∧
      ¬ ωLanguage.IsRegular A.language := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, 1, incrementingAutomaton,
    incrementingAutomaton_standing.1, incrementingAutomaton_standing.2, ?_, ?_, ?_⟩
  · intro Q' E' _ n' B hsym
    rw [incrementingAutomaton_language]
    exact no_finite_symbolic_recognizes_incrementing B hsym
  · intro Q' E' _ n' B hsym
    rw [incrementingAutomaton_language]
    exact no_finite_symbolic_alt_recognizes_incrementing B hsym
  · rw [incrementingAutomaton_language]
    exact incrementingLang_not_omegaRegular

/-! ### Infinite-State Symbolic Automaton (Figure 1a, `main.tex:549-552, 580-601`) -/

/-- Infinite-state symbolic co-Büchi automaton over `Option ℤ`
recognizing `incrementingLang`: `none` transitions on `x = z` to `some z`, and `some z`
transitions on `x = z + 1` to `some (z + 1)`. Every state and edge is visited at most once,
so the co-Büchi condition holds for every infinite run. -/
def infiniteCounterAutomaton :
    ObligationAutomaton (liaTheory Unit) (Option ℤ) (ℤ ⊕ ℤ) 1 where
  src
    | Sum.inl _ => none
    | Sum.inr z => some z
  tgt
    | Sum.inl z => some z
    | Sum.inr z => some (z + 1)
  guard
    | Sum.inl z => liaEq (liaVar ()) (liaConst z)
    | Sum.inr z => liaEq (liaVar ()) (liaConst (z + 1))
  obl _ := Obligation.empty
  initial := {none}
  accSet _ := {Sum.inl 0}
  acc := EmersonLei.coBuchi

theorem infiniteCounterAutomaton_isSymbolic : infiniteCounterAutomaton.IsSymbolic := by
  rw [ObligationAutomaton.isSymbolic_iff]
  intro _
  rfl

theorem infiniteCounterAutomaton_language :
    infiniteCounterAutomaton.language = incrementingLang := by
  apply ωLanguage.mem_ext
  intro w
  rw [ObligationAutomaton.mem_language_iff, mem_incrementingLang_iff_step]
  constructor
  · rintro ⟨ρ, haccRun⟩
    have hrun := ((ObligationAutomaton.acceptingRun_iff _ _ _).mp haccRun).1
    have h0 : ∃ z₀ : ℤ, ρ 0 = Sum.inl z₀ := by
      cases h : ρ 0 with
      | inl z => exact ⟨z, rfl⟩
      | inr z =>
        have hi := hrun.init
        rw [h] at hi
        simp [infiniteCounterAutomaton] at hi
    rcases h0 with ⟨z₀, hz₀⟩
    have hρ : ∀ i, ρ (i + 1) = Sum.inr (z₀ + i) := by
      intro i
      induction i with
      | zero =>
        have hc := hrun.consecutive 0
        rw [hz₀] at hc
        cases h1 : ρ 1 with
        | inl z =>
          rw [h1] at hc
          simp [infiniteCounterAutomaton] at hc
        | inr z =>
          rw [h1] at hc
          simp only [infiniteCounterAutomaton, Option.some.injEq] at hc
          simp [hc]
      | succ i ih =>
        have hc := hrun.consecutive (i + 1)
        rw [ih] at hc
        cases hn : ρ (i + 2) with
        | inl z =>
          rw [hn] at hc
          simp [infiniteCounterAutomaton] at hc
        | inr z =>
          rw [hn] at hc
          simp only [infiniteCounterAutomaton, Option.some.injEq] at hc
          rw [← hc]
          push_cast
          ring_nf
    have hw0 : w 0 () = z₀ := by
      have hg := hrun.guard_sat 0
      rw [hz₀] at hg
      change (liaTheory Unit).evalPred (liaEq (liaVar ()) (liaConst z₀)) (w 0) at hg
      rwa [evalPred_liaEq, evalTerm_liaVar, evalTerm_liaConst] at hg
    have hwsucc : ∀ i : ℕ, w (i + 1) () = z₀ + i + 1 := by
      intro i
      have hg := hrun.guard_sat (i + 1)
      rw [hρ i] at hg
      change (liaTheory Unit).evalPred (liaEq (liaVar ()) (liaConst (z₀ + i + 1))) (w (i + 1)) at hg
      rwa [evalPred_liaEq, evalTerm_liaVar, evalTerm_liaConst] at hg
    intro i
    cases i with
    | zero =>
      have h1 := hwsucc 0
      push_cast at h1
      linarith
    | succ i =>
      have h1 := hwsucc (i + 1)
      have h0' := hwsucc i
      push_cast at h1
      linarith
  · intro hstep
    have hval : ∀ i : ℕ, w i () = w 0 () + i := (mem_incrementingLang_iff_step w).mpr hstep
    let ρ : ℕ → ℤ ⊕ ℤ
      | 0 => Sum.inl (w 0 ())
      | i + 1 => Sum.inr (w 0 () + i)
    refine ⟨ρ, (ObligationAutomaton.acceptingRun_iff _ _ _).mpr ⟨?_, ?_⟩⟩
    · refine ⟨Set.mem_singleton _, ?_, ?_, fun _ ↦ Obligation.satisfies_empty _ _⟩
      · intro i
        cases i with
        | zero => simp [ρ, infiniteCounterAutomaton]
        | succ i =>
          simp only [ρ, infiniteCounterAutomaton, Option.some.injEq]
          push_cast
          ring
      · intro i
        cases i with
        | zero =>
          change (liaTheory Unit).evalPred (liaEq (liaVar ()) (liaConst (w 0 ()))) (w 0)
          rw [evalPred_liaEq, evalTerm_liaVar, evalTerm_liaConst]
        | succ i =>
          change (liaTheory Unit).evalPred
            (liaEq (liaVar ()) (liaConst (w 0 () + i + 1))) (w (i + 1))
          rw [evalPred_liaEq, evalTerm_liaVar, evalTerm_liaConst, hval (i + 1)]
          push_cast
          ring
    · change EmersonLei.coBuchi.Satisfies (infiniteCounterAutomaton.accTrace ρ)
      rw [EmersonLei.satisfies_coBuchi_iff]
      refine (Set.finite_singleton 0).subset ?_
      intro i hi
      rw [Set.mem_ofPred_eq, ObligationAutomaton.mem_accTrace_iff] at hi
      cases i with
      | zero => exact Set.mem_singleton 0
      | succ i => simp [ρ, infiniteCounterAutomaton] at hi

/-! ### Projection onto `x` and Section 2 Complement / Nonce Examples -/

/-- Project an ω-language over variables `(x, y) : Fin 2` onto variable `x = 0`. -/
def projX (L : ωLanguage (liaTheory (Fin 2)).Valuation) :
    ωLanguage (liaTheory Unit).Valuation :=
  L.map (fun v _ ↦ v 0)

theorem mem_projX_iff (L : ωLanguage (liaTheory (Fin 2)).Valuation)
    (wx : (liaTheory Unit).Word) :
    wx ∈ projX L ↔ ∃ w ∈ L, ∀ i, w i 0 = wx i () := by
  change wx ∈ L.map (fun v _ ↦ v 0) ↔ _
  rw [ωLanguage.mem_def, ωLanguage.map_def]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, fun _ ↦ rfl⟩
  · rintro ⟨w, hw, heq⟩
    refine ⟨w, hw, ?_⟩
    ext i u
    exact heq i

/-- The 3-state Büchi obligation automaton of Figure 1(c) (`\label{fig:sequence3}`,
`main.tex:615-641`) over variables `x = 0, y = 1` recognizing `incrementingLangᶜ` via
projection onto `x`. -/
noncomputable def incrementingComplAutomaton :
    ObligationAutomaton (liaTheory (Fin 2)) (Fin 3) (Fin 4) 1 where
  src
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 2
  tgt
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 2
  guard
    | ⟨0, _⟩ => (liaTheory (Fin 2)).topPred
    | ⟨1, _⟩ => liaEq (liaVar 1) (liaVar 0)
    | ⟨2, _⟩ => liaNe (liaVar 1) (liaVar 0)
    | ⟨3, _⟩ => (liaTheory (Fin 2)).topPred
  obl
    | ⟨0, _⟩ => Obligation.singleton 1 (liaAdd (liaVar 0) (liaConst 1))
    | ⟨1, _⟩ => Obligation.singleton 1 (liaAdd (liaVar 0) (liaConst 1))
    | ⟨2, _⟩ => Obligation.empty
    | ⟨3, _⟩ => Obligation.empty
  initial := {0}
  accSet _ := {3}
  acc := EmersonLei.buchi

/-- **Characterization of Figure 1(c) (`main.tex:633-641`):** The `x`-projection of the
language of `incrementingComplAutomaton` equals `incrementingLangᶜ`. -/
theorem incrementingComplAutomaton_proj_language :
    projX incrementingComplAutomaton.language = incrementingLangᶜ := by
  classical
  apply ωLanguage.mem_ext
  intro wx
  rw [mem_projX_iff, ωLanguage.mem_compl, mem_incrementingLang_iff_step]
  constructor
  · rintro ⟨w, hw, hproj⟩ hstep
    rcases (ObligationAutomaton.mem_language_iff _ _).mp hw with ⟨ρ, haccRun⟩
    rcases (ObligationAutomaton.acceptingRun_iff _ _ _).mp haccRun with ⟨hrun, hacc⟩
    have hinf : { i : ℕ | (0 : Fin 1) ∈ incrementingComplAutomaton.accTrace ρ i }.Infinite :=
      (EmersonLei.satisfies_buchi_iff _).mp hacc
    -- By induction, `ρ 0 = 0`, and for every `i ≥ 1`, `ρ i = 1` with `w i 1 = w i 0`!
    have h0 : ρ 0 = 0 := by
      have hi := hrun.init
      cases h : ρ 0 with
      | mk val hlt =>
        match val, hlt with
        | 0, _ => rfl
        | 1, _ => rw [h] at hi; simp [incrementingComplAutomaton] at hi
        | 2, _ => rw [h] at hi; simp [incrementingComplAutomaton] at hi
        | 3, _ => rw [h] at hi; simp [incrementingComplAutomaton] at hi
    have hstay : ∀ i : ℕ, ρ (i + 1) = 1 ∧ w (i + 1) 1 = w (i + 1) 0 := by
      intro i
      induction i with
      | zero =>
        have hc := hrun.consecutive 0
        rw [h0] at hc
        have ho := hrun.obl_sat 0
        rw [h0] at ho
        change (Obligation.singleton (T := liaTheory (Fin 2)) 1
          (liaAdd (liaVar 0) (liaConst 1))).Satisfies (w 0) (w 1) at ho
        rw [Obligation.satisfies_singleton, evalTerm_liaAdd, evalTerm_liaVar,
          evalTerm_liaConst] at ho
        have hxy : w 1 1 = w 1 0 := by
          rw [ho, hproj 0, hproj 1, hstep 0]
        have hρ1 : ρ 1 = 1 := by
          cases h : ρ 1 with
          | mk val hlt =>
            match val, hlt with
            | 0, _ => rw [h] at hc; simp [incrementingComplAutomaton] at hc
            | 1, _ => rfl
            | 2, _ =>
              have hg := hrun.guard_sat 1
              rw [h] at hg
              change (liaTheory (Fin 2)).evalPred (liaNe (liaVar 1) (liaVar 0)) (w 1) at hg
              rw [evalPred_liaNe, evalTerm_liaVar, evalTerm_liaVar] at hg
              exact False.elim (hg hxy)
            | 3, _ => rw [h] at hc; simp [incrementingComplAutomaton] at hc
        exact ⟨hρ1, hxy⟩
      | succ i ih =>
        have hc := hrun.consecutive (i + 1)
        rw [ih.1] at hc
        have ho := hrun.obl_sat (i + 1)
        rw [ih.1] at ho
        change (Obligation.singleton (T := liaTheory (Fin 2)) 1
          (liaAdd (liaVar 0) (liaConst 1))).Satisfies (w (i + 1)) (w (i + 2)) at ho
        rw [Obligation.satisfies_singleton, evalTerm_liaAdd, evalTerm_liaVar,
          evalTerm_liaConst] at ho
        have hxy : w (i + 2) 1 = w (i + 2) 0 := by
          rw [ho, hproj (i + 1), hproj (i + 2), hstep (i + 1)]
        have hρn : ρ (i + 2) = 1 := by
          cases h : ρ (i + 2) with
          | mk val hlt =>
            match val, hlt with
            | 0, _ => rw [h] at hc; simp [incrementingComplAutomaton] at hc
            | 1, _ => rfl
            | 2, _ =>
              have hg := hrun.guard_sat (i + 2)
              rw [h] at hg
              change (liaTheory (Fin 2)).evalPred (liaNe (liaVar 1) (liaVar 0)) (w (i + 2)) at hg
              rw [evalPred_liaNe, evalTerm_liaVar, evalTerm_liaVar] at hg
              exact False.elim (hg hxy)
            | 3, _ => rw [h] at hc; simp [incrementingComplAutomaton] at hc
        exact ⟨hρn, hxy⟩
    rcases hinf.nonempty with ⟨i, hi⟩
    rw [Set.mem_ofPred_eq, ObligationAutomaton.mem_accTrace_iff] at hi
    cases i with
    | zero =>
      rw [h0] at hi
      simp [incrementingComplAutomaton] at hi
    | succ i =>
      rw [(hstay i).1] at hi
      simp [incrementingComplAutomaton] at hi
  · intro hnot
    push Not at hnot
    let k := Nat.find hnot
    have hk_ne : wx (k + 1) () ≠ wx k () + 1 := Nat.find_spec hnot
    have hk_min : ∀ j < k, wx (j + 1) () = wx j () + 1 := by
      intro j hj
      by_contra hne
      exact Nat.find_min hnot hj hne
    let w : (liaTheory (Fin 2)).Word :=
      ⟨fun i ↦ fun v ↦
        if v = 0 then wx i ()
        else match i with
          | 0 => 0
          | j + 1 => wx j () + 1⟩
    have hw0 : ∀ i, w i 0 = wx i () := fun _ ↦ rfl
    have hw1 : ∀ j, w (j + 1) 1 = wx j () + 1 := fun _ ↦ rfl
    refine ⟨w, ?_, hw0⟩
    let ρ : ℕ → Fin 4 := fun i ↦
      if i = 0 then 0
      else if i ≤ k then 1
      else if i = k + 1 then 2
      else 3
    have hρ0 : ρ 0 = 0 := rfl
    have hρ_mid : ∀ {i}, i ≠ 0 → i ≤ k → ρ i = 1 := by
      intro i h0 hle; simp only [ρ, h0, ↓reduceIte, hle]
    have hρ_eq : ρ (k + 1) = 2 := by
      have h0 : k + 1 ≠ 0 := by omega
      have hle : ¬ k + 1 ≤ k := by omega
      simp only [ρ, h0, ↓reduceIte, hle]
    have hρ_tail : ∀ {i}, k + 1 < i → ρ i = 3 := by
      intro i hgt
      have h0 : i ≠ 0 := by omega
      have hle : ¬ i ≤ k := by omega
      have hne : i ≠ k + 1 := by omega
      simp only [ρ, h0, ↓reduceIte, hle, hne]
    rw [ObligationAutomaton.mem_language_iff]
    refine ⟨ρ, (ObligationAutomaton.acceptingRun_iff _ _ _).mpr ⟨?_, ?_⟩⟩
    · refine ⟨by rw [hρ0]; exact Set.mem_singleton _, ?_, ?_, ?_⟩
      · intro i
        by_cases h0 : i = 0
        · subst h0
          rw [hρ0]
          by_cases hk0 : k = 0
          · have h1 : ρ 1 = 2 := by simpa [hk0] using hρ_eq
            rw [h1]; rfl
          · rw [hρ_mid (by omega) (by omega)]; rfl
        · by_cases hle : i ≤ k
          · rw [hρ_mid h0 hle]
            by_cases h1 : i + 1 ≤ k
            · rw [hρ_mid (by omega) h1]; rfl
            · have heq : i + 1 = k + 1 := by omega
              rw [heq, hρ_eq]; rfl
          · by_cases heq : i = k + 1
            · rw [heq, hρ_eq, hρ_tail (by omega)]; rfl
            · rw [hρ_tail (by omega), hρ_tail (by omega)]; rfl
      · intro i
        by_cases h0 : i = 0
        · subst h0; rw [hρ0]; exact (liaTheory (Fin 2)).evalPred_top _
        · by_cases hle : i ≤ k
          · rw [hρ_mid h0 hle]
            change (liaTheory (Fin 2)).evalPred (liaEq (liaVar 1) (liaVar 0)) (w i)
            rw [evalPred_liaEq, evalTerm_liaVar, evalTerm_liaVar]
            cases i with
            | zero => contradiction
            | succ j =>
              rw [hw1, hw0]
              exact (hk_min j (by omega)).symm
          · by_cases heq : i = k + 1
            · rw [heq, hρ_eq]
              change (liaTheory (Fin 2)).evalPred (liaNe (liaVar 1) (liaVar 0)) (w (k + 1))
              rw [evalPred_liaNe, evalTerm_liaVar, evalTerm_liaVar, hw1, hw0]
              exact hk_ne.symm
            · rw [hρ_tail (by omega)]; exact (liaTheory (Fin 2)).evalPred_top _
      · intro i
        by_cases h0 : i = 0
        · subst h0; rw [hρ0]
          change (Obligation.singleton (T := liaTheory (Fin 2)) 1
            (liaAdd (liaVar 0) (liaConst 1))).Satisfies (w 0) (w 1)
          rw [Obligation.satisfies_singleton, evalTerm_liaAdd, evalTerm_liaVar,
            evalTerm_liaConst, hw1, hw0]
        · by_cases hle : i ≤ k
          · rw [hρ_mid h0 hle]
            change (Obligation.singleton (T := liaTheory (Fin 2)) 1
              (liaAdd (liaVar 0) (liaConst 1))).Satisfies (w i) (w (i + 1))
            rw [Obligation.satisfies_singleton, evalTerm_liaAdd, evalTerm_liaVar,
              evalTerm_liaConst, hw1, hw0]
          · by_cases heq : i = k + 1
            · rw [heq, hρ_eq]; exact Obligation.satisfies_empty _ _
            · rw [hρ_tail (by omega)]; exact Obligation.satisfies_empty _ _
    · change EmersonLei.buchi.Satisfies (incrementingComplAutomaton.accTrace ρ)
      rw [EmersonLei.satisfies_buchi_iff, ← Nat.frequently_atTop_iff_infinite,
        Filter.frequently_atTop]
      intro N
      refine ⟨max N (k + 2), le_max_left _ _, ?_⟩
      rw [ObligationAutomaton.mem_accTrace_iff, hρ_tail (by omega)]
      exact Set.mem_singleton _

/-! ### Non-Repeating Values `𝒩once_x` and Its Complement (Figures 2a, 2b, 6) -/

/-- The language `𝒩once_x` (`main.tex:654-655`) of words over `x` where every value of `x`
appears at most once (injective sequences). -/
def nonceLang : ωLanguage (liaTheory Unit).Valuation :=
  { w : (liaTheory Unit).Word | Function.Injective (fun i ↦ w i ()) }

theorem mem_nonceLang_iff (w : (liaTheory Unit).Word) :
    w ∈ nonceLang ↔ Function.Injective (fun i ↦ w i ()) := by rfl

/-- The 3-state nondeterministic BOA of Figure 2(a) (`\label{fig:noncec}`, `main.tex:699-712`)
over variables `x = 0, y = 1` recognizing `𝒩once_xᶜ` via projection onto `x`. -/
noncomputable def nonceComplAutomaton :
    ObligationAutomaton (liaTheory (Fin 2)) (Fin 3) (Fin 5) 1 where
  src
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 1
    | ⟨4, _⟩ => 2
  tgt
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 1
    | ⟨4, _⟩ => 2
  guard
    | ⟨0, _⟩ => (liaTheory (Fin 2)).topPred
    | ⟨1, _⟩ => liaEq (liaVar 0) (liaVar 1)
    | ⟨2, _⟩ => liaNe (liaVar 0) (liaVar 1)
    | ⟨3, _⟩ => liaNe (liaVar 0) (liaVar 1)
    | ⟨4, _⟩ => (liaTheory (Fin 2)).topPred
  obl
    | ⟨0, _⟩ => Obligation.singleton 1 (liaVar 0)
    | ⟨1, _⟩ => Obligation.empty
    | ⟨2, _⟩ => Obligation.singleton 1 (liaVar 0)
    | ⟨3, _⟩ => Obligation.singleton 1 (liaVar 1)
    | ⟨4, _⟩ => Obligation.empty
  initial := {0}
  accSet _ := {4}
  acc := EmersonLei.buchi

/-- **Characterization of Figure 2(a) (`main.tex:658-668`):** The `x`-projection of the
language of `nonceComplAutomaton` equals `nonceLangᶜ`. -/
theorem nonceComplAutomaton_proj_language :
    projX nonceComplAutomaton.language = nonceLangᶜ := by
  classical
  apply ωLanguage.mem_ext
  intro wx
  rw [mem_projX_iff, ωLanguage.mem_compl, mem_nonceLang_iff]
  constructor
  · rintro ⟨w, hw, hproj⟩ hinj
    rcases (ObligationAutomaton.mem_language_iff _ _).mp hw with ⟨ρ, haccRun⟩
    rcases (ObligationAutomaton.acceptingRun_iff _ _ _).mp haccRun with ⟨hrun, hacc⟩
    have hinf : { i : ℕ | (0 : Fin 1) ∈ nonceComplAutomaton.accTrace ρ i }.Infinite :=
      (EmersonLei.satisfies_buchi_iff _).mp hacc
    have h0 : ρ 0 = 0 := by
      have hi := hrun.init
      cases h : ρ 0 with
      | mk val hlt =>
        match val, hlt with
        | 0, _ => rfl
        | 1, _ => rw [h] at hi; simp [nonceComplAutomaton] at hi
        | 2, _ => rw [h] at hi; simp [nonceComplAutomaton] at hi
        | 3, _ => rw [h] at hi; simp [nonceComplAutomaton] at hi
        | 4, _ => rw [h] at hi; simp [nonceComplAutomaton] at hi
    -- Invariant: for every `i ≥ 1`, `ρ i ∈ {2, 3}` (staying at state 1) and
    -- `∃ m < i, w i 1 = w m 0`.
    have hstay : ∀ i : ℕ, (ρ (i + 1) = 2 ∨ ρ (i + 1) = 3) ∧ ∃ m < i + 1, w (i + 1) 1 = w m 0 := by
      intro i
      induction i with
      | zero =>
        have hc := hrun.consecutive 0
        rw [h0] at hc
        have ho := hrun.obl_sat 0
        rw [h0] at ho
        change (Obligation.singleton (T := liaTheory (Fin 2)) 1
          (liaVar 0)).Satisfies (w 0) (w 1) at ho
        rw [Obligation.satisfies_singleton, evalTerm_liaVar] at ho
        have hmem : ∃ m < 1, w 1 1 = w m 0 := ⟨0, Nat.zero_lt_one, ho⟩
        refine ⟨?_, hmem⟩
        cases h : ρ 1 with
        | mk val hlt =>
          match val, hlt with
          | 0, _ => rw [h] at hc; simp [nonceComplAutomaton] at hc
          | 1, _ =>
            have hg := hrun.guard_sat 1
            rw [h] at hg
            change (liaTheory (Fin 2)).evalPred (liaEq (liaVar 0) (liaVar 1)) (w 1) at hg
            rw [evalPred_liaEq, evalTerm_liaVar, evalTerm_liaVar, ho, hproj 1, hproj 0] at hg
            exact False.elim (Nat.one_ne_zero (hinj hg))
          | 2, _ => exact Or.inl rfl
          | 3, _ => exact Or.inr rfl
          | 4, _ => rw [h] at hc; simp [nonceComplAutomaton] at hc
      | succ i ih =>
        rcases ih with ⟨hρi, m, hm, hwy⟩
        have hc := hrun.consecutive (i + 1)
        have hmem : ∃ m' < i + 2, w (i + 2) 1 = w m' 0 := by
          rcases hρi with h2 | h3
          · have ho := hrun.obl_sat (i + 1)
            rw [h2] at ho
            change (Obligation.singleton (T := liaTheory (Fin 2)) 1 (liaVar 0)).Satisfies
              (w (i + 1)) (w (i + 2)) at ho
            rw [Obligation.satisfies_singleton, evalTerm_liaVar] at ho
            exact ⟨i + 1, Nat.lt_succ_self _, ho⟩
          · have ho := hrun.obl_sat (i + 1)
            rw [h3] at ho
            change (Obligation.singleton (T := liaTheory (Fin 2)) 1 (liaVar 1)).Satisfies
              (w (i + 1)) (w (i + 2)) at ho
            rw [Obligation.satisfies_singleton, evalTerm_liaVar, hwy] at ho
            exact ⟨m, Nat.lt_trans hm (Nat.lt_succ_self _), ho⟩
        have hsrc1 : nonceComplAutomaton.src (ρ (i + 2)) = 1 := by
          rcases hρi with h2 | h3
          · rw [h2] at hc; exact hc.symm
          · rw [h3] at hc; exact hc.symm
        refine ⟨?_, hmem⟩
        cases h : ρ (i + 2) with
        | mk val hlt =>
          match val, hlt with
          | 0, _ => rw [h] at hsrc1; simp [nonceComplAutomaton] at hsrc1
          | 1, _ =>
            have hg := hrun.guard_sat (i + 2)
            rw [h] at hg
            change (liaTheory (Fin 2)).evalPred (liaEq (liaVar 0) (liaVar 1)) (w (i + 2)) at hg
            rw [evalPred_liaEq, evalTerm_liaVar, evalTerm_liaVar] at hg
            rcases hmem with ⟨m', hm', hwy'⟩
            rw [hwy', hproj (i + 2), hproj m'] at hg
            have heq := hinj hg
            omega
          | 2, _ => exact Or.inl rfl
          | 3, _ => exact Or.inr rfl
          | 4, _ => rw [h] at hsrc1; simp [nonceComplAutomaton] at hsrc1
    rcases hinf.nonempty with ⟨i, hi⟩
    rw [Set.mem_ofPred_eq, ObligationAutomaton.mem_accTrace_iff] at hi
    cases i with
    | zero =>
      rw [h0] at hi
      simp [nonceComplAutomaton] at hi
    | succ i =>
      rcases (hstay i).1 with h2 | h3
      · rw [h2] at hi; simp [nonceComplAutomaton] at hi
      · rw [h3] at hi; simp [nonceComplAutomaton] at hi
  · intro hnotinj
    have hex_dup : ∃ j : ℕ, ∃ a < j, wx a () = wx j () := by
      unfold Function.Injective at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨a, b, heq, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨b, a, hlt, heq⟩
      · exact ⟨a, b, hgt, heq.symm⟩
    let j := Nat.find hex_dup
    have hj_spec : ∃ a < j, wx a () = wx j () := Nat.find_spec hex_dup
    rcases hj_spec with ⟨a, haj, haeq⟩
    have hj_min : ∀ b < j, ∀ c < b, wx c () ≠ wx b () := by
      intro b hbj c hcb heq
      exact Nat.find_min hex_dup hbj ⟨c, hcb, heq⟩
    -- Build `w`: store `x` up to step `a`, then hold `wx a ()` until step `j`.
    let w : (liaTheory (Fin 2)).Word :=
      ⟨fun i ↦ fun v ↦
        if v = 0 then wx i ()
        else match i with
          | 0 => 0
          | k + 1 => if k ≤ a then wx k () else wx a ()⟩
    have hw0 : ∀ i, w i 0 = wx i () := fun _ ↦ rfl
    have hw1_le : ∀ {k}, k ≤ a → w (k + 1) 1 = wx k () := by
      intro k hk
      change (if k ≤ a then wx k () else wx a ()) = wx k ()
      simp [hk]
    have hw1_gt : ∀ {k}, ¬ k ≤ a → w (k + 1) 1 = wx a () := by
      intro k hk
      change (if k ≤ a then wx k () else wx a ()) = wx a ()
      simp [hk]
    refine ⟨w, ?_, hw0⟩
    let ρ : ℕ → Fin 5 := fun i ↦
      if i = 0 then 0
      else if i ≤ a then 2
      else if i < j then 3
      else if i = j then 1
      else 4
    have hρ0 : ρ 0 = 0 := rfl
    have hρ_a : ∀ {i}, i ≠ 0 → i ≤ a → ρ i = 2 := by
      intro i h0 hle; simp only [ρ, h0, ↓reduceIte, hle]
    have hρ_hold : ∀ {i}, a < i → i < j → ρ i = 3 := by
      intro i hgt hlt
      have h0 : i ≠ 0 := by omega
      have hle : ¬ i ≤ a := by omega
      simp only [ρ, h0, ↓reduceIte, hle, hlt]
    have hρ_j : ρ j = 1 := by
      have h0 : j ≠ 0 := by omega
      have hle : ¬ j ≤ a := by omega
      have hlt : ¬ j < j := lt_irrefl j
      simp only [ρ, h0, ↓reduceIte, hle, hlt]
    have hρ_tail : ∀ {i}, j < i → ρ i = 4 := by
      intro i hgt
      have h0 : i ≠ 0 := by omega
      have hle : ¬ i ≤ a := by omega
      have hlt : ¬ i < j := by omega
      have hne : i ≠ j := by omega
      simp only [ρ, h0, ↓reduceIte, hle, hlt, hne]
    rw [ObligationAutomaton.mem_language_iff]
    refine ⟨ρ, (ObligationAutomaton.acceptingRun_iff _ _ _).mpr ⟨?_, ?_⟩⟩
    · refine ⟨by rw [hρ0]; exact Set.mem_singleton _, ?_, ?_, ?_⟩
      · intro i
        by_cases h0 : i = 0
        · subst h0; rw [hρ0]
          by_cases ha : 1 ≤ a
          · rw [hρ_a (by omega) ha]; rfl
          · by_cases hj1 : 1 < j
            · rw [hρ_hold (by omega) hj1]; rfl
            · have heq : 1 = j := by omega
              have h1 : ρ 1 = 1 := by rw [heq]; exact hρ_j
              rw [Nat.zero_add, h1]; rfl
        · by_cases hlea : i ≤ a
          · rw [hρ_a h0 hlea]
            by_cases h1 : i + 1 ≤ a
            · rw [hρ_a (by omega) h1]; rfl
            · by_cases hltj : i + 1 < j
              · rw [hρ_hold (by omega) hltj]; rfl
              · have heq : i + 1 = j := by omega
                rw [heq, hρ_j]; rfl
          · by_cases hltj : i < j
            · rw [hρ_hold (by omega) hltj]
              by_cases hltj1 : i + 1 < j
              · rw [hρ_hold (by omega) hltj1]; rfl
              · have heq : i + 1 = j := by omega
                rw [heq, hρ_j]; rfl
            · by_cases heqj : i = j
              · rw [heqj, hρ_j, hρ_tail (by omega)]; rfl
              · rw [hρ_tail (by omega), hρ_tail (by omega)]; rfl
      · intro i
        by_cases h0 : i = 0
        · subst h0; rw [hρ0]; exact (liaTheory (Fin 2)).evalPred_top _
        · by_cases hlea : i ≤ a
          · rw [hρ_a h0 hlea]
            change (liaTheory (Fin 2)).evalPred (liaNe (liaVar 0) (liaVar 1)) (w i)
            rw [evalPred_liaNe, evalTerm_liaVar, evalTerm_liaVar]
            cases i with
            | zero => contradiction
            | succ k =>
              rw [hw0, hw1_le (by omega)]
              exact (hj_min (k + 1) (by omega) k (Nat.lt_succ_self k)).symm
          · by_cases hltj : i < j
            · rw [hρ_hold (by omega) hltj]
              change (liaTheory (Fin 2)).evalPred (liaNe (liaVar 0) (liaVar 1)) (w i)
              rw [evalPred_liaNe, evalTerm_liaVar, evalTerm_liaVar]
              cases i with
              | zero => contradiction
              | succ k =>
                rw [hw0]
                by_cases hka : k ≤ a
                · have hkeq : k = a := by omega
                  rw [hw1_le hka]
                  exact (hj_min (k + 1) hltj k (Nat.lt_succ_self k)).symm
                · rw [hw1_gt hka]
                  exact (hj_min (k + 1) hltj a (by omega)).symm
            · by_cases heqj : i = j
              · rw [heqj, hρ_j]
                change (liaTheory (Fin 2)).evalPred (liaEq (liaVar 0) (liaVar 1)) (w j)
                rw [evalPred_liaEq, evalTerm_liaVar, evalTerm_liaVar]
                cases hj_pos : j with
                | zero => omega
                | succ k =>
                  rw [hw0]
                  by_cases hka : k ≤ a
                  · have hkeqa : k = a := by omega
                    rw [hw1_le hka, ← hj_pos, hkeqa]
                    exact haeq.symm
                  · rw [hw1_gt hka, ← hj_pos]
                    exact haeq.symm
              · rw [hρ_tail (by omega)]; exact (liaTheory (Fin 2)).evalPred_top _
      · intro i
        by_cases h0 : i = 0
        · subst h0; rw [hρ0]
          change (Obligation.singleton (T := liaTheory (Fin 2)) 1 (liaVar 0)).Satisfies (w 0) (w 1)
          rw [Obligation.satisfies_singleton, evalTerm_liaVar, hw1_le (Nat.zero_le a), hw0]
        · by_cases hlea : i ≤ a
          · rw [hρ_a h0 hlea]
            change (Obligation.singleton (T := liaTheory (Fin 2)) 1 (liaVar 0)).Satisfies
              (w i) (w (i + 1))
            rw [Obligation.satisfies_singleton, evalTerm_liaVar, hw1_le hlea, hw0]
          · by_cases hltj : i < j
            · rw [hρ_hold (by omega) hltj]
              change (Obligation.singleton (T := liaTheory (Fin 2)) 1 (liaVar 1)).Satisfies
                (w i) (w (i + 1))
              rw [Obligation.satisfies_singleton, evalTerm_liaVar]
              cases i with
              | zero => contradiction
              | succ k =>
                rw [hw1_gt (by omega)]
                by_cases hka : k ≤ a
                · have hkeqa : k = a := by omega
                  rw [hw1_le hka, hkeqa]
                · rw [hw1_gt hka]
            · by_cases heqj : i = j
              · rw [heqj, hρ_j]; exact Obligation.satisfies_empty _ _
              · rw [hρ_tail (by omega)]; exact Obligation.satisfies_empty _ _
    · change EmersonLei.buchi.Satisfies (nonceComplAutomaton.accTrace ρ)
      rw [EmersonLei.satisfies_buchi_iff, ← Nat.frequently_atTop_iff_infinite,
        Filter.frequently_atTop]
      intro N
      refine ⟨max N (j + 1), le_max_left _ _, ?_⟩
      rw [ObligationAutomaton.mem_accTrace_iff, hρ_tail (by omega)]
      exact Set.mem_singleton _

/-- Branch-local `y`-register sequence along an obligation choice sequence `c : ℕ → Bool`
in the universal execution tree of Figure 2(b) / Figure 6 (`main.tex:669-697, 1460-1534`):
at step `0`, `y₁ = x₀`; at step `i ≥ 1`, `c i = true` executes `y ↦ x` (`y_{i+1} = xᵢ`) and
`c i = false` executes `y ↦ y` (`y_{i+1} = yᵢ`). -/
def nonceBranchY (wx : ωSequence ℤ) (c : ℕ → Bool) : ℕ → ℤ
  | 0 => wx 0
  | 1 => wx 0
  | i + 2 => if c (i + 1) then wx (i + 1) else nonceBranchY wx c (i + 1)

/-- A branch `c` in the universal execution tree of Figure 2(b) / Figure 6 accepts iff it
never enters the non-accepting sink `q₃` (i.e. `xᵢ ≠ yᵢ` holds at every step `i ≥ 1`). -/
def nonceBranchAccepts (wx : ωSequence ℤ) (c : ℕ → Bool) : Prop :=
  ∀ i : ℕ, wx (i + 1) ≠ nonceBranchY wx c (i + 1)

/-- **Characterization of Figure 2(b) & Figure 6 (`main.tex:686-697, 1460-1534`):** Every
obligation-consistent branch in the universal execution tree stays in the accepting gadget
`{q₁, q₂}` iff `wx` belongs to `𝒩once_x` (all values of `x` are pairwise distinct). -/
theorem nonceUniversalTree_iff_injective (wx : ωSequence ℤ) :
    (∀ c : ℕ → Bool, nonceBranchAccepts wx c) ↔ Function.Injective wx := by
  constructor
  · intro hall
    have hlt_false : ∀ a b : ℕ, a < b → wx a = wx b → False := by
      intro a b hlt hab
      -- Choose `c` to update `y ↦ x` at steps `1..a`, then hold `y ↦ y` until step `b`.
      let c : ℕ → Bool := fun i ↦ decide (i ≤ a)
      have hy_hold : ∀ k : ℕ, a ≤ k → nonceBranchY wx c (k + 1) = wx a := by
        intro k hk
        induction k with
        | zero =>
          have ha0 : a = 0 := Nat.eq_zero_of_le_zero hk
          subst ha0
          rfl
        | succ k ih =>
          by_cases hka : k + 1 = a
          · subst hka
            simp [nonceBranchY, c]
          · have hkle : a ≤ k := by omega
            have hnotle : ¬ k + 1 ≤ a := by omega
            simp [nonceBranchY, c, hnotle, ih hkle]
      have hb_ge : a ≤ b - 1 := by omega
      have hb_eq : (b - 1) + 1 = b := by omega
      have hcontra := hall c (b - 1)
      rw [hb_eq] at hcontra
      have hyb := hy_hold (b - 1) hb_ge
      rw [hb_eq] at hyb
      rw [hyb] at hcontra
      exact hcontra hab.symm
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_false a b hlt hab
    · exact hlt_false b a hgt hab.symm
  · intro hinj c i
    -- Prove by induction that for every `k`, `∃ m ≤ k, nonceBranchY wx c (k + 1) = wx m`.
    have hex : ∀ k : ℕ, ∃ m ≤ k, nonceBranchY wx c (k + 1) = wx m := by
      intro k
      induction k with
      | zero => exact ⟨0, le_rfl, rfl⟩
      | succ k ih =>
        by_cases hck : c (k + 1) = true
        · refine ⟨k + 1, le_rfl, ?_⟩
          simp [nonceBranchY, hck]
        · rcases ih with ⟨m, hmk, hm⟩
          refine ⟨m, Nat.le_succ_of_le hmk, ?_⟩
          simp [nonceBranchY, hck, hm]
    rcases hex i with ⟨m, hmi, hm⟩
    rw [hm]
    intro heq
    have hidx := hinj heq
    omega

end Papers.arxiv_2512_02873
