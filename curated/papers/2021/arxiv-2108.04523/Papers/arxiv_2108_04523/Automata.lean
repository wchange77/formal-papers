module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stavros Tripakis, Karen Rudie,
   "Decentralized Observation of Discrete-Event Systems: At Least One Can Tell",
   arXiv:2108.04523, https://arxiv.org/abs/2108.04523. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.EpsilonNFA
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Relation
public import Papers.arxiv_2108_04523.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sets
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring
import Papers.arxiv_2108_04523.Equivalences

/-!
# Automata Constructions, Product Emptiness Reduction, and Finite-State Observers

Formalizes the automata-theoretic constructions of Sections 2.1, 4.1, and 4.2 of Stavros Tripakis
and Karen Rudie, *Decentralized Observation of Discrete-Event Systems: At Least One Can Tell*
(`arXiv:2108.04523`, `main.tex`):

## Main definitions

- `projENFA`: `εNFA` recognizing `P_S(L(M))` with the same state set `Q` as `M` by replacing
  transitions on letters outside `S` with `ε`-transitions (Section 2.1, `main.tex:73-74`).
- `invProjDFA`: `DFA` recognizing `P_S⁻¹(L(M))` with the same state set `Q` as `M` by adding
  self-loops for letters outside `S` (Section 2.1, `main.tex:76`).
- `diffDFA`: product `DFA` recognizing `L(A_L) \ L(A_K)` with `p · m` states (`main.tex:562-566`).
- `ProdState`, `prodInit`, `prodAccept`, `prodStep`: asynchronous-`ε` / synchronous-letter product
  transition graph checking emptiness of `(⋂ i, P_i⁻¹(P_i(L(A)))) ∩ L(B) ∩ L(C)`
  (Section 4.1, `main.tex:568-580`).
- `mkProductObserver`: synchronous-product `TauCeti.DFAO` local observer realizing `Y / N / U`
  from complete DFAs for `P_i(K)` and `P_i(L \ K)` (Section 4.2, `main.tex:607-630`).

## Main results

- `accepts_projENFA`, `isRegular_projLang`: regularity closure under natural projection.
- `accepts_invProjDFA`, `isRegular_invProjLang`: regularity closure under inverse projection.
- `exists_prodReach_accept_iff`, `oct_iff_no_reach`: exact equivalence between `OCT` and
  unreachability of accepting states in the two product automata of cardinalities `p · m^(n + 1)`
  (`card_cond1State`) and `p^(n + 2) · m^(n + 1)` (`card_cond2State`).
- `exists_finiteStateObservers_of_oct`: Theorem 7 (`thm_finite-state-observer`,
  `main.tex:602-668`), existence of finite-state decentralized `TauCeti.DFAO` observers realizing
  the canonical local observer functions whenever `OCT` holds for regular languages `K ≤ L`.
-/

public section

namespace Papers.arxiv_2108_04523

universe u v w

variable {α : Type u}

/-! ### Projection `εNFA` and Inverse Projection `DFA` (Section 2.1) -/

/-- Projection `εNFA` for `P_S(L(M))` (`main.tex:73-74`, `main.tex:569-570`): keeps the exact
state set `Q` of `M`, retains transitions on `a ∈ S`, and converts transitions on `a ∉ S` into
`ε`-transitions (`none`). -/
def projENFA {Q : Type v} (S : Set α) (M : DFA α Q) : εNFA S Q where
  step q
    | some a => {M.step q a.1}
    | none => {q' | ∃ a : α, a ∉ S ∧ M.step q a = q'}
  start := {M.start}
  accept := M.accept

private theorem exists_word_of_isPath_projENFA {Q : Type v} {S : Set α} {M : DFA α Q}
    {s t : Q} {x' : List (Option S)} (h : (projENFA S M).IsPath s t x') :
    ∃ w : List α, M.evalFrom s w = t ∧ proj S w = x'.reduceOption := by
  induction h with
  | nil s =>
    exact ⟨[], rfl, proj_nil S⟩
  | cons q₁ q₀ q₂ oa xs hstep _ ih =>
    obtain ⟨w, hwEval, hwProj⟩ := ih
    cases oa with
    | none =>
      obtain ⟨a, haNot, haStep⟩ := hstep
      refine ⟨a :: w, ?_, ?_⟩
      · rw [DFA.evalFrom_cons, haStep, hwEval]
      · rw [proj_cons_of_notMem haNot, hwProj, List.reduceOption_cons_of_none]
    | some a =>
      have haStep : M.step q₀ a.1 = q₁ := (Set.mem_singleton_iff.mp hstep).symm
      refine ⟨a.1 :: w, ?_, ?_⟩
      · rw [DFA.evalFrom_cons, haStep, hwEval]
      · rw [proj_cons_of_mem a.2, hwProj, List.reduceOption_cons_of_some]

private theorem isPath_projENFA_of_word {Q : Type v} (S : Set α) (M : DFA α Q)
    (s : Q) (w : List α) :
    ∃ x' : List (Option S), x'.reduceOption = proj S w ∧
      (projENFA S M).IsPath s (M.evalFrom s w) x' := by
  classical
  induction w generalizing s with
  | nil =>
    exact ⟨[], by simp, εNFA.IsPath.nil s⟩
  | cons a w ih =>
    obtain ⟨x', hxProj, hxPath⟩ := ih (M.step s a)
    by_cases ha : a ∈ S
    · refine ⟨some ⟨a, ha⟩ :: x', ?_, ?_⟩
      · rw [List.reduceOption_cons_of_some, hxProj, proj_cons_of_mem ha]
      · exact εNFA.IsPath.cons (M.step s a) s (M.evalFrom (M.step s a) w)
          (some ⟨a, ha⟩) x' (Set.mem_singleton _) hxPath
    · refine ⟨none :: x', ?_, ?_⟩
      · rw [List.reduceOption_cons_of_none, hxProj, proj_cons_of_notMem ha]
      · exact εNFA.IsPath.cons (M.step s a) s (M.evalFrom (M.step s a) w)
          none x' ⟨a, ha, rfl⟩ hxPath

/-- The projection `εNFA` accepts precisely `P_S(L(M))`. -/
theorem accepts_projENFA {Q : Type v} (S : Set α) (M : DFA α Q) :
    (projENFA S M).accepts = projLang S M.accepts := by
  ext σ
  rw [εNFA.mem_accepts_iff_exists_path, mem_projLang_iff]
  constructor
  · rintro ⟨s₁, s₂, x', hs₁, hs₂, rfl, hPath⟩
    have hs₁Eq : s₁ = M.start := Set.mem_singleton_iff.mp hs₁
    subst hs₁Eq
    obtain ⟨w, hwEval, hwProj⟩ := exists_word_of_isPath_projENFA hPath
    refine ⟨w, ?_, hwProj⟩
    rw [DFA.mem_accepts, DFA.eval, hwEval]
    exact hs₂
  · rintro ⟨w, hwAcc, rfl⟩
    obtain ⟨x', hxProj, hxPath⟩ := isPath_projENFA_of_word S M M.start w
    exact ⟨M.start, M.eval w, x', Set.mem_singleton _, (DFA.mem_accepts (M := M)).mp hwAcc,
      hxProj, hxPath⟩

/-- Regular languages are closed under natural projection `P_S` (Section 2.1, `main.tex:73-74`). -/
theorem isRegular_projLang {S : Set α} {L : Language α} (hL : L.IsRegular) :
    (projLang S L).IsRegular := by
  classical
  obtain ⟨Q, _, M, rfl⟩ := hL
  refine ⟨Set Q, inferInstance, (projENFA S M).toNFA.toDFA, ?_⟩
  rw [NFA.toDFA_correct, εNFA.toNFA_correct, accepts_projENFA]

/-- Inverse projection `DFA` for `P_S⁻¹(L(M))` (`main.tex:76`, `main.tex:570`): adds self-loops
on all letters `a ∉ S` at every state of `M`, keeping the exact state set `Q`. -/
noncomputable def invProjDFA {Q : Type v} (S : Set α) (M : DFA S Q) : DFA α Q where
  step q a := by
    classical
    exact if h : a ∈ S then M.step q ⟨a, h⟩ else q
  start := M.start
  accept := M.accept

theorem evalFrom_invProjDFA {Q : Type v} (S : Set α) (M : DFA S Q) (q : Q) (w : List α) :
    (invProjDFA S M).evalFrom q w = M.evalFrom q (proj S w) := by
  classical
  induction w generalizing q with
  | nil =>
    rw [DFA.evalFrom_nil, proj_nil, DFA.evalFrom_nil]
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    by_cases ha : a ∈ S
    · have hstep : (invProjDFA S M).step q a = M.step q ⟨a, ha⟩ := by
        simp [invProjDFA, ha]
      rw [hstep, ih, proj_cons_of_mem ha, DFA.evalFrom_cons]
    · have hstep : (invProjDFA S M).step q a = q := by
        simp [invProjDFA, ha]
      rw [hstep, ih, proj_cons_of_notMem ha]

/-- The inverse-projection `DFA` accepts precisely `P_S⁻¹(L(M))`. -/
theorem accepts_invProjDFA {Q : Type v} (S : Set α) (M : DFA S Q) :
    (invProjDFA S M).accepts = invProjLang S M.accepts := by
  ext w
  rw [DFA.mem_accepts, mem_invProjLang_iff, DFA.mem_accepts, DFA.eval, DFA.eval,
    evalFrom_invProjDFA]
  rfl

/-- Regular languages are closed under inverse projection `P_S⁻¹` (Section 2.1, `main.tex:76`). -/
theorem isRegular_invProjLang {S : Set α} {M : Language S} (hM : M.IsRegular) :
    (invProjLang S M).IsRegular := by
  obtain ⟨Q, _, A, rfl⟩ := hM
  exact ⟨Q, inferInstance, invProjDFA S A, accepts_invProjDFA S A⟩

/-! ### Difference DFA (`main.tex:562-566`) -/

/-- Product `DFA` recognizing `L(A_L) \ L(A_K) = L(A_L) ∩ L(A_K)ᶜ` with `|Q_L| · |Q_K|` states
(`main.tex:562-566`). -/
def diffDFA {Q_L Q_K : Type v} (A_L : DFA α Q_L) (A_K : DFA α Q_K) :
    DFA α (Q_L × Q_K) :=
  A_L.inter A_Kᶜ

theorem accepts_diffDFA {Q_L Q_K : Type v} (A_L : DFA α Q_L) (A_K : DFA α Q_K) :
    (diffDFA A_L A_K).accepts = A_L.accepts \ A_K.accepts := by
  ext w
  rw [diffDFA, DFA.accepts_inter, DFA.accepts_compl, Language.mem_inf]
  rfl

theorem mem_diffDFA_accept_iff {Q_L Q_K : Type v} (A_L : DFA α Q_L) (A_K : DFA α Q_K)
    (q : Q_L × Q_K) :
    q ∈ (diffDFA A_L A_K).accept ↔ q.1 ∈ A_L.accept ∧ q.2 ∉ A_K.accept := by
  simp [diffDFA, DFA.inter, DFA.compl_def]

/-- Set difference `L \ K` of two regular languages is regular. -/
theorem isRegular_sdiff {L K : Language α} (hL : L.IsRegular) (hK : K.IsRegular) :
    (L \ K).IsRegular := by
  obtain ⟨Q_L, _, A_L, rfl⟩ := hL
  obtain ⟨Q_K, _, A_K, rfl⟩ := hK
  exact ⟨Q_L × Q_K, inferInstance, diffDFA A_L A_K, accepts_diffDFA A_L A_K⟩

/-! ### Unified Product `ε`-NFA Transition Graph (Section 4.1, `main.tex:568-580`) -/

/-- State type `(Fin n → Q_A) × Q_B × Q_C` of the synchronous-letter / asynchronous-`ε` product
automaton checking emptiness of `(⋂ i, P_i⁻¹(P_i(L(A)))) ∩ L(B) ∩ L(C)`. -/
abbrev ProdState (Q_A : Type*) (Q_B : Type*) (Q_C : Type*) (n : ℕ) : Type _ :=
  (Fin n → Q_A) × Q_B × Q_C

/-- Initial state `(q_{A,0}, …, q_{A,0}, q_{B,0}, q_{C,0})` of the product automaton. -/
def prodInit {Q_A Q_B Q_C : Type*} {n : ℕ}
    (A : DFA α Q_A) (B : DFA α Q_B) (C : DFA α Q_C) : ProdState Q_A Q_B Q_C n :=
  (fun _ ↦ A.start, B.start, C.start)

/-- Accepting predicate of the product automaton: all `n + 2` components accept. -/
def prodAccept {Q_A Q_B Q_C : Type*} {n : ℕ}
    (A : DFA α Q_A) (B : DFA α Q_B) (C : DFA α Q_C) (q : ProdState Q_A Q_B Q_C n) : Prop :=
  (∀ i : Fin n, q.1 i ∈ A.accept) ∧ q.2.1 ∈ B.accept ∧ q.2.2 ∈ C.accept

theorem prodAccept_iff {Q_A Q_B Q_C : Type*} {n : ℕ}
    (A : DFA α Q_A) (B : DFA α Q_B) (C : DFA α Q_C) (q : ProdState Q_A Q_B Q_C n) :
    prodAccept A B C q ↔ (∀ i : Fin n, q.1 i ∈ A.accept) ∧ q.2.1 ∈ B.accept ∧ q.2.2 ∈ C.accept :=
  Iff.rfl

/-- One-step transition relation of the product automaton: either a synchronous letter step on
some `a : α` (advancing observable `A`-components, holding unobservable `A`-components via
self-loops, and advancing `B` and `C`), or an asynchronous `ε`-step in some component `i` along
an unobservable letter `a ∉ obs i`. -/
def prodStep {Q_A Q_B Q_C : Type*} {n : ℕ} (obs : Fin n → Set α)
    (A : DFA α Q_A) (B : DFA α Q_B) (C : DFA α Q_C)
    (q q' : ProdState Q_A Q_B Q_C n) : Prop := by
  classical
  exact
    (∃ a : α, q' = (fun i ↦ if a ∈ obs i then A.step (q.1 i) a else q.1 i,
      B.step q.2.1 a, C.step q.2.2 a)) ∨
    (∃ (i : Fin n) (a : α), a ∉ obs i ∧ q' = (Function.update q.1 i (A.step (q.1 i) a), q.2))

theorem prodStep_iff {Q_A Q_B Q_C : Type*} {n : ℕ} (obs : Fin n → Set α)
    (A : DFA α Q_A) (B : DFA α Q_B) (C : DFA α Q_C)
    (q q' : ProdState Q_A Q_B Q_C n) :
    prodStep obs A B C q q' ↔
      (∃ a : α, q' = (fun i ↦ by classical exact if a ∈ obs i then A.step (q.1 i) a else q.1 i,
        B.step q.2.1 a, C.step q.2.2 a)) ∨
      (∃ (i : Fin n) (a : α), a ∉ obs i ∧
        q' = (Function.update q.1 i (A.step (q.1 i) a), q.2)) := by
  classical
  rfl

theorem prodStep_letter {Q_A Q_B Q_C : Type*} {n : ℕ} (obs : Fin n → Set α)
    (A : DFA α Q_A) (B : DFA α Q_B) (C : DFA α Q_C)
    (q : ProdState Q_A Q_B Q_C n) (a : α) :
    prodStep obs A B C q
      (fun i ↦ by classical exact if a ∈ obs i then A.step (q.1 i) a else q.1 i,
        B.step q.2.1 a, C.step q.2.2 a) := by
  classical
  exact Or.inl ⟨a, rfl⟩

theorem prodStep_eps {Q_A Q_B Q_C : Type*} {n : ℕ} (obs : Fin n → Set α)
    (A : DFA α Q_A) (B : DFA α Q_B) (C : DFA α Q_C)
    (q : ProdState Q_A Q_B Q_C n) (i : Fin n) {a : α} (ha : a ∉ obs i) :
    prodStep obs A B C q (Function.update q.1 i (A.step (q.1 i) a), q.2) := by
  classical
  exact Or.inr ⟨i, a, ha, rfl⟩

private theorem prodReach_sound {Q_A Q_B Q_C : Type*} {n : ℕ} (obs : Fin n → Set α)
    (A : DFA α Q_A) (B : DFA α Q_B) (C : DFA α Q_C) {q : ProdState Q_A Q_B Q_C n}
    (hReach : Relation.ReflTransGen (prodStep obs A B C) (prodInit A B C) q) :
    ∃ (w : List α) (u : Fin n → List α),
      (∀ i : Fin n, proj (obs i) (u i) = proj (obs i) w) ∧
      (∀ i : Fin n, A.eval (u i) = q.1 i) ∧
      B.eval w = q.2.1 ∧ C.eval w = q.2.2 := by
  classical
  induction hReach with
  | refl =>
    exact ⟨[], fun _ ↦ [], fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl⟩
  | @tail q₁ q₂ _ hStep ih =>
    obtain ⟨w, u, hProj, hA, hB, hC⟩ := ih
    rcases hStep with ⟨a, rfl⟩ | ⟨i₀, a, haNot, rfl⟩
    · refine ⟨w ++ [a], fun i ↦ if a ∈ obs i then u i ++ [a] else u i, ?_, ?_, ?_, ?_⟩
      · intro i
        by_cases ha : a ∈ obs i
        · simp only [ha, ↓reduceIte, proj_append, hProj i]
        · simp only [ha, ↓reduceIte, proj_append, proj_singleton_of_notMem ha, List.append_nil,
            hProj i]
      · intro i
        by_cases ha : a ∈ obs i
        · simp only [ha, ↓reduceIte, DFA.eval_append_singleton, hA i]
        · simp only [ha, ↓reduceIte, hA i]
      · rw [DFA.eval_append_singleton, hB]
      · rw [DFA.eval_append_singleton, hC]
    · refine ⟨w, Function.update u i₀ (u i₀ ++ [a]), ?_, ?_, hB, hC⟩
      · intro i
        by_cases hi : i = i₀
        · subst hi
          rw [Function.update_self, proj_append, proj_singleton_of_notMem haNot,
            List.append_nil, hProj i]
        · rw [Function.update_of_ne hi, hProj i]
      · intro i
        by_cases hi : i = i₀
        · subst hi
          dsimp only
          rw [Function.update_self, Function.update_self, DFA.eval_append_singleton, hA i]
        · dsimp only
          rw [Function.update_of_ne hi, Function.update_of_ne hi, hA i]

private theorem prodReach_eps_word {Q_A Q_B Q_C : Type*} {n : ℕ} (obs : Fin n → Set α)
    (A : DFA α Q_A) (B : DFA α Q_B) (C : DFA α Q_C)
    (f : Fin n → Q_A) (qB : Q_B) (qC : Q_C) (i : Fin n) (v : List α)
    (hv : ∀ b ∈ v, b ∉ obs i) :
    Relation.ReflTransGen (prodStep obs A B C)
      (f, qB, qC) (Function.update f i (A.evalFrom (f i) v), qB, qC) := by
  induction v generalizing f with
  | nil =>
    simp only [DFA.evalFrom_nil, Function.update_eq_self]
    exact Relation.ReflTransGen.refl
  | cons b bs ih =>
    have hb : b ∉ obs i := hv b (by simp)
    have hbs : ∀ c ∈ bs, c ∉ obs i := fun c hc ↦ hv c (by simp [hc])
    have h1 : prodStep obs A B C (f, qB, qC) (Function.update f i (A.step (f i) b), qB, qC) :=
      prodStep_eps obs A B C (f, qB, qC) i hb
    have h2 := ih (Function.update f i (A.step (f i) b)) hbs
    rw [Function.update_self, Function.update_idem, ← DFA.evalFrom_cons] at h2
    exact Relation.ReflTransGen.head h1 h2

private theorem prodReach_eps_all {Q_A Q_B Q_C : Type*} {n : ℕ} (obs : Fin n → Set α)
    (A : DFA α Q_A) (B : DFA α Q_B) (C : DFA α Q_C)
    (f : Fin n → Q_A) (qB : Q_B) (qC : Q_C) (v : Fin n → List α)
    (hv : ∀ i : Fin n, ∀ b ∈ v i, b ∉ obs i) :
    Relation.ReflTransGen (prodStep obs A B C)
      (f, qB, qC) (fun i ↦ A.evalFrom (f i) (v i), qB, qC) := by
  suffices ∀ k : ℕ, k ≤ n →
      Relation.ReflTransGen (prodStep obs A B C)
        (f, qB, qC) (fun i ↦ if i.1 < k then A.evalFrom (f i) (v i) else f i, qB, qC) by
    simpa [Fin.is_lt] using this n le_rfl
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hPrev := ih hk'
    let g : Fin n → Q_A := fun i ↦ if i.1 < k then A.evalFrom (f i) (v i) else f i
    let idx : Fin n := ⟨k, hk⟩
    have hgIdx : g idx = f idx := by simp [g, idx]
    have hNext := prodReach_eps_word obs A B C g qB qC idx (v idx) (hv idx)
    have hEq : Function.update g idx (A.evalFrom (g idx) (v idx)) =
        fun i ↦ if i.1 < k + 1 then A.evalFrom (f i) (v i) else f i := by
      funext i
      by_cases hi : i = idx
      · subst hi
        simp [hgIdx, idx]
      · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
        rw [Function.update_of_ne hi]
        dsimp only [g]
        by_cases hlt : i.1 < k
        · have hlt' : i.1 < k + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hlt']
        · have hlt' : ¬ i.1 < k + 1 := by omega
          simp [hlt, hlt']
    rw [hEq] at hNext
    exact hPrev.trans hNext

private theorem notMem_of_proj_eq_nil {S : Set α} {u : List α} (h : proj S u = []) :
    ∀ b ∈ u, b ∉ S := by
  induction u with
  | nil => intro b hb; cases hb
  | cons a rest ih =>
    by_cases ha : a ∈ S
    · rw [proj_cons_of_mem ha] at h
      cases h
    · rw [proj_cons_of_notMem ha] at h
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hbRest
      · exact ha
      · exact ih h b hbRest

private theorem split_of_proj_eq_cons {S : Set α} {u : List α} {a : α} {ha : a ∈ S} {σ : List S}
    (h : proj S u = ⟨a, ha⟩ :: σ) :
    ∃ pre suf : List α, u = pre ++ a :: suf ∧ (∀ b ∈ pre, b ∉ S) ∧ proj S suf = σ := by
  induction u with
  | nil =>
    rw [proj_nil] at h
    cases h
  | cons b rest ih =>
    by_cases hb : b ∈ S
    · rw [proj_cons_of_mem hb] at h
      injection h with hHead hTail
      have hba : b = a := congrArg Subtype.val hHead
      subst hba
      exact ⟨[], rest, rfl, fun _ hMem ↦ (by cases hMem), hTail⟩
    · rw [proj_cons_of_notMem hb] at h
      obtain ⟨pre, suf, hEq, hPre, hSuf⟩ := ih h
      refine ⟨b :: pre, suf, by rw [hEq]; rfl, ?_, hSuf⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcPre
      · exact hb
      · exact hPre c hcPre

private theorem prodReach_complete_from {Q_A Q_B Q_C : Type*} {n : ℕ} (obs : Fin n → Set α)
    (A : DFA α Q_A) (B : DFA α Q_B) (C : DFA α Q_C)
    (w : List α) (f : Fin n → Q_A) (qB : Q_B) (qC : Q_C) (u : Fin n → List α)
    (hProj : ∀ i : Fin n, proj (obs i) (u i) = proj (obs i) w) :
    Relation.ReflTransGen (prodStep obs A B C)
      (f, qB, qC)
      (fun i ↦ A.evalFrom (f i) (u i), B.evalFrom qB w, C.evalFrom qC w) := by
  classical
  induction w generalizing f qB qC u with
  | nil =>
    have hUnobs : ∀ i : Fin n, ∀ b ∈ u i, b ∉ obs i := fun i ↦
      notMem_of_proj_eq_nil (by simpa using hProj i)
    simpa [DFA.evalFrom_nil] using prodReach_eps_all obs A B C f qB qC u hUnobs
  | cons a w' ih =>
    have hSplit : ∀ i : Fin n, ∃ pre suf : List α,
        (∀ b ∈ pre, b ∉ obs i) ∧
        proj (obs i) suf = proj (obs i) w' ∧
        (a ∈ obs i → u i = pre ++ a :: suf) ∧
        (a ∉ obs i → u i = pre ++ suf) := by
      intro i
      by_cases ha : a ∈ obs i
      · have hi : proj (obs i) (u i) = ⟨a, ha⟩ :: proj (obs i) w' := by
          rw [hProj i, proj_cons_of_mem ha]
        obtain ⟨pre, suf, hEq, hPre, hSuf⟩ := split_of_proj_eq_cons hi
        exact ⟨pre, suf, hPre, hSuf, fun _ ↦ hEq, fun hNot ↦ absurd ha hNot⟩
      · have hi : proj (obs i) (u i) = proj (obs i) w' := by
          rw [hProj i, proj_cons_of_notMem ha]
        exact ⟨[], u i, fun _ hMem ↦ (by cases hMem), hi,
          fun hMem ↦ absurd hMem ha, fun _ ↦ rfl⟩
    choose pre suf hPre hSuf hEqMem hEqNotMem using hSplit
    let f₁ : Fin n → Q_A := fun i ↦ A.evalFrom (f i) (pre i)
    let f₂ : Fin n → Q_A := fun i ↦ if a ∈ obs i then A.step (f₁ i) a else f₁ i
    have hStep1 : Relation.ReflTransGen (prodStep obs A B C) (f, qB, qC) (f₁, qB, qC) :=
      prodReach_eps_all obs A B C f qB qC pre hPre
    have hStep2 : prodStep obs A B C (f₁, qB, qC) (f₂, B.step qB a, C.step qC a) :=
      prodStep_letter obs A B C (f₁, qB, qC) a
    have hStep3 : Relation.ReflTransGen (prodStep obs A B C)
        (f₂, B.step qB a, C.step qC a)
        (fun i ↦ A.evalFrom (f₂ i) (suf i), B.evalFrom (B.step qB a) w',
          C.evalFrom (C.step qC a) w') :=
      ih f₂ (B.step qB a) (C.step qC a) suf hSuf
    have hFinalEq : (fun i ↦ A.evalFrom (f₂ i) (suf i)) = fun i ↦ A.evalFrom (f i) (u i) := by
      funext i
      by_cases ha : a ∈ obs i
      · simp only [f₂, f₁, ha, ↓reduceIte]
        rw [hEqMem i ha, DFA.evalFrom_of_append, DFA.evalFrom_cons]
      · simp only [f₂, f₁, ha, ↓reduceIte]
        rw [hEqNotMem i ha, DFA.evalFrom_of_append]
    rw [hFinalEq, ← DFA.evalFrom_cons, ← DFA.evalFrom_cons] at hStep3
    exact hStep1.trans (Relation.ReflTransGen.head hStep2 hStep3)

/-- Exact characterization of reachability in the product automaton: an accepting state is
reachable from `prodInit A B C` if and only if
`(⋂ i, P_i⁻¹(P_i(L(A)))) ∩ L(B) ∩ L(C)` is nonempty. -/
theorem exists_prodReach_accept_iff {Q_A Q_B Q_C : Type*} {n : ℕ} (obs : Fin n → Set α)
    (A : DFA α Q_A) (B : DFA α Q_B) (C : DFA α Q_C) :
    (∃ q : ProdState Q_A Q_B Q_C n,
      Relation.ReflTransGen (prodStep obs A B C) (prodInit A B C) q ∧ prodAccept A B C q) ↔
    ∃ w : List α,
      (∀ i : Fin n, w ∈ invProjLang (obs i) (projLang (obs i) A.accepts)) ∧
      w ∈ B.accepts ∧ w ∈ C.accepts := by
  constructor
  · rintro ⟨q, hReach, hAcc⟩
    obtain ⟨w, u, hProj, hA, hB, hC⟩ := prodReach_sound obs A B C hReach
    obtain ⟨hAccA, hAccB, hAccC⟩ := (prodAccept_iff A B C q).mp hAcc
    refine ⟨w, fun i ↦ ?_, ?_, ?_⟩
    · rw [mem_invProjLang_projLang_iff]
      refine ⟨u i, ?_, hProj i⟩
      rw [DFA.mem_accepts, hA i]
      exact hAccA i
    · rw [DFA.mem_accepts, hB]
      exact hAccB
    · rw [DFA.mem_accepts, hC]
      exact hAccC
  · rintro ⟨w, hInter, hB, hC⟩
    have hAll : ∀ i : Fin n, ∃ uᵢ ∈ A.accepts, proj (obs i) uᵢ = proj (obs i) w := fun i ↦
      (mem_invProjLang_projLang_iff).mp (hInter i)
    choose u huA huProj using hAll
    have hReach := prodReach_complete_from obs A B C w (fun _ ↦ A.start) B.start C.start u huProj
    refine ⟨(fun i ↦ A.eval (u i), B.eval w, C.eval w), hReach, ?_⟩
    rw [prodAccept_iff]
    exact ⟨fun i ↦ (DFA.mem_accepts (M := A)).mp (huA i),
      (DFA.mem_accepts (M := B)).mp hB,
      (DFA.mem_accepts (M := C)).mp hC⟩

/-- Condition (11) (`eq_subsetK`, `main.tex:496`) holds iff no accepting state is reachable in the
first product automaton (`A_1 × A_{Kᶜ}` of cardinality `p · m^(n + 1)`). -/
theorem cond1_subset_iff_no_reach {Q_K Q_L : Type*} {n : ℕ} (obs : Fin n → Set α)
    (A_K : DFA α Q_K) (A_L : DFA α Q_L) :
    ((⋂ i : Fin n, invProjLang (obs i) (projLang (obs i) A_K.accepts)) ∩
        A_L.accepts ⊆ A_K.accepts) ↔
      ¬ ∃ q : ProdState Q_K Q_L Q_K n,
        Relation.ReflTransGen (prodStep obs A_K A_L A_Kᶜ) (prodInit A_K A_L A_Kᶜ) q ∧
        prodAccept A_K A_L A_Kᶜ q := by
  rw [exists_prodReach_accept_iff]
  constructor
  · rintro hSub ⟨w, hInter, hL, hNotK⟩
    rw [DFA.accepts_compl] at hNotK
    exact hNotK (hSub ⟨Set.mem_iInter.mpr hInter, hL⟩)
  · intro hNo w ⟨hInter, hL⟩
    by_contra hNotK
    exact hNo ⟨w, Set.mem_iInter.mp hInter, hL, by rwa [DFA.accepts_compl]⟩

/-- Condition (12) (`eq_subsetNotK`, `main.tex:498`) holds iff no accepting state is reachable in
the second product automaton (`A_2 × A_{(L \ K)ᶜ}` of cardinality `p^(n + 2) · m^(n + 1)`). -/
theorem cond2_subset_iff_no_reach {Q_K Q_L : Type v} {n : ℕ} (obs : Fin n → Set α)
    (A_K : DFA α Q_K) (A_L : DFA α Q_L) :
    ((⋂ i : Fin n, invProjLang (obs i) (projLang (obs i) (A_L.accepts \ A_K.accepts))) ∩
        A_L.accepts ⊆ A_L.accepts \ A_K.accepts) ↔
      ¬ ∃ q : ProdState (Q_L × Q_K) Q_L (Q_L × Q_K) n,
        Relation.ReflTransGen
          (prodStep obs (diffDFA A_L A_K) A_L (diffDFA A_L A_K)ᶜ)
          (prodInit (diffDFA A_L A_K) A_L (diffDFA A_L A_K)ᶜ) q ∧
        prodAccept (diffDFA A_L A_K) A_L (diffDFA A_L A_K)ᶜ q := by
  rw [exists_prodReach_accept_iff]
  simp only [accepts_diffDFA, DFA.accepts_compl]
  constructor
  · rintro hSub ⟨w, hInter, hL, hNotDiff⟩
    exact hNotDiff (hSub ⟨Set.mem_iInter.mpr hInter, hL⟩)
  · intro hNo w ⟨hInter, hL⟩
    by_contra hNotDiff
    exact hNo ⟨w, Set.mem_iInter.mp hInter, hL, hNotDiff⟩

/-- Combined product-automaton characterization of `OCT` for DFA-recognized languages `K ≤ L`
(Section 4.1, `main.tex:560-581`). -/
theorem oct_iff_no_reach {Q_K Q_L : Type v} {n : ℕ} (obs : Fin n → Set α)
    (A_K : DFA α Q_K) (A_L : DFA α Q_L) (hKL : A_K.accepts ≤ A_L.accepts) :
    OCT obs A_K.accepts A_L.accepts ↔
      (¬ ∃ q : ProdState Q_K Q_L Q_K n,
        Relation.ReflTransGen (prodStep obs A_K A_L A_Kᶜ) (prodInit A_K A_L A_Kᶜ) q ∧
        prodAccept A_K A_L A_Kᶜ q) ∧
      (¬ ∃ q : ProdState (Q_L × Q_K) Q_L (Q_L × Q_K) n,
        Relation.ReflTransGen
          (prodStep obs (diffDFA A_L A_K) A_L (diffDFA A_L A_K)ᶜ)
          (prodInit (diffDFA A_L A_K) A_L (diffDFA A_L A_K)ᶜ) q ∧
        prodAccept (diffDFA A_L A_K) A_L (diffDFA A_L A_K)ᶜ q) := by
  rw [oct_iff_langoct obs hKL, langoct_iff,
    cond1_subset_iff_no_reach obs A_K A_L, cond2_subset_iff_no_reach obs A_K A_L]

/-- Exact state cardinality of the first product automaton (`main.tex:575`):
`|Q_K|^n · |Q_L| · |Q_K| = |Q_L| · |Q_K|^(n + 1)`. -/
theorem card_cond1State {Q_K Q_L : Type*} [Fintype Q_K] [Fintype Q_L] (n : ℕ) :
    Fintype.card (ProdState Q_K Q_L Q_K n) = Fintype.card Q_L * (Fintype.card Q_K) ^ (n + 1) := by
  simp only [ProdState, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

/-- Exact state cardinality of the second product automaton (`main.tex:578`):
`(|Q_L| · |Q_K|)^n · |Q_L| · (|Q_L| · |Q_K|) = |Q_L|^(n + 2) · |Q_K|^(n + 1)`. -/
theorem card_cond2State {Q_K Q_L : Type*} [Fintype Q_K] [Fintype Q_L] (n : ℕ) :
    Fintype.card (ProdState (Q_L × Q_K) Q_L (Q_L × Q_K) n) =
      (Fintype.card Q_L) ^ (n + 2) * (Fintype.card Q_K) ^ (n + 1) := by
  simp only [ProdState, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

/-! ### Finite-State OCT Observers (Section 4.2, Theorem 7 `thm_finite-state-observer`) -/

/-- Converts a Mathlib `DFA` into a Boolean-output `TauCeti.DFAO` with identical states and
transitions. -/
noncomputable def dfaToBoolDFAO {β : Type u} {Q : Type v} (M : DFA β Q) :
    TauCeti.DFAO β Q Bool where
  step := M.step
  start := M.start
  output q := by
    classical
    exact decide (q ∈ M.accept)

theorem eval_dfaToBoolDFAO {β : Type u} {Q : Type v} (M : DFA β Q) (w : List β) :
    (dfaToBoolDFAO M).eval w = M.eval w := by
  have hFrom : ∀ s : Q, (dfaToBoolDFAO M).evalFrom s w = M.evalFrom s w := by
    induction w with
    | nil =>
      intro s
      rw [TauCeti.DFAO.evalFrom_nil, DFA.evalFrom_nil]
    | cons a ws ih =>
      intro s
      rw [TauCeti.DFAO.evalFrom_cons, DFA.evalFrom_cons]
      exact ih (M.step s a)
  rw [TauCeti.DFAO.eval_eq_evalFrom, DFA.eval]
  exact hFrom M.start

/-- State-label map `(q₁ ∈ F₁, q₂ ∈ F₂) ↦ {Y, N, U}` from the proof of Theorem 7
(`main.tex:624-628`). -/
def pairOutcome : Bool × Bool → ObsOutcome
  | (true, false) => .Y
  | (false, true) => .N
  | (_, _) => .U

/-- Synchronous product finite-state observer `O_i` built from complete DFAs `A₁` (recognizing
`P_i(K)`) and `A₂` (recognizing `P_i(L \ K)`) via `TauCeti.DFAO.prod` and
`TauCeti.DFAO.mapOutput` (`main.tex:607-630`). -/
noncomputable def mkProductObserver {n : ℕ} {obs : Fin n → Set α} {i : Fin n}
    {Q₁ Q₂ : Type v} [Fintype Q₁] [Fintype Q₂]
    (A₁ : DFA (obs i) Q₁) (A₂ : DFA (obs i) Q₂) : FiniteStateObserver.{u, v} obs i where
  State := Q₁ × Q₂
  fintypeState := inferInstance
  automaton := ((dfaToBoolDFAO A₁).prod (dfaToBoolDFAO A₂)).mapOutput pairOutcome

/-- The synchronous-product observer realizes the canonical local observer function of Equation (7)
on every word `σ ∈ Σ_i*` (`main.tex:631-668`). -/
theorem mkProductObserver_observe_eq {n : ℕ} {obs : Fin n → Set α} {i : Fin n}
    {K L : Language α} {Q₁ Q₂ : Type v} [Fintype Q₁] [Fintype Q₂]
    (A₁ : DFA (obs i) Q₁) (A₂ : DFA (obs i) Q₂)
    (hA₁ : A₁.accepts = projLang (obs i) K)
    (hA₂ : A₂.accepts = projLang (obs i) (L \ K))
    (σ : List (obs i)) :
    (mkProductObserver A₁ A₂).observe σ = canonicalObserver obs K L i σ := by
  classical
  rw [FiniteStateObserver.observe_eq]
  change (((dfaToBoolDFAO A₁).prod (dfaToBoolDFAO A₂)).mapOutput pairOutcome).output
      ((((dfaToBoolDFAO A₁).prod (dfaToBoolDFAO A₂)).mapOutput pairOutcome).eval σ) =
    canonicalObserver obs K L i σ
  rw [TauCeti.DFAO.mapOutput_output, TauCeti.DFAO.eval_mapOutput, TauCeti.DFAO.eval_prod,
    TauCeti.DFAO.prod_output, eval_dfaToBoolDFAO, eval_dfaToBoolDFAO]
  have h1 : (dfaToBoolDFAO A₁).output (A₁.eval σ) = true ↔ σ ∈ projLang (obs i) K := by
    rw [← hA₁, DFA.mem_accepts]
    simp [dfaToBoolDFAO]
  have h2 : (dfaToBoolDFAO A₂).output (A₂.eval σ) = true ↔ σ ∈ projLang (obs i) (L \ K) := by
    rw [← hA₂, DFA.mem_accepts]
    simp [dfaToBoolDFAO]
  cases hb₁ : (dfaToBoolDFAO A₁).output (A₁.eval σ) <;>
    cases hb₂ : (dfaToBoolDFAO A₂).output (A₂.eval σ)
  · symm
    change canonicalObserver obs K L i σ = .U
    rw [canonicalObserver_eq_U_iff]
    have hn1 : σ ∉ projLang (obs i) K := by simp [← h1, hb₁]
    have hn2 : σ ∉ projLang (obs i) (L \ K) := by simp [← h2, hb₂]
    simp [hn1, hn2]
  · symm
    change canonicalObserver obs K L i σ = .N
    rw [canonicalObserver_eq_N_iff]
    exact ⟨h2.mp hb₂, by simp [← h1, hb₁]⟩
  · symm
    change canonicalObserver obs K L i σ = .Y
    rw [canonicalObserver_eq_Y_iff]
    exact ⟨h1.mp hb₁, by simp [← h2, hb₂]⟩
  · symm
    change canonicalObserver obs K L i σ = .U
    rw [canonicalObserver_eq_U_iff]
    have hm1 : σ ∈ projLang (obs i) K := h1.mp hb₁
    have hm2 : σ ∈ projLang (obs i) (L \ K) := h2.mp hb₂
    simp [hm1, hm2]

/-- Theorem 7 (`thm_finite-state-observer`, `main.tex:602-668`): if `K` and `L` are regular
languages with `K ≤ L` and `OCT` holds, then there exists a family of finite-state decentralized
observers `O_i` (`TauCeti.DFAO` over `obs i` with output in `{Y, N, U}`) such that every `O_i`
realizes the canonical local observer function `f_i` on all `σ ∈ Σ_i*` and the family satisfies
the `ALTOCT` condition (`eq_atleastonecantell`). -/
theorem exists_finiteStateObservers_of_oct {n : ℕ} (obs : Fin n → Set α)
    {K L : Language α} (hK : K.IsRegular) (hL : L.IsRegular) (hOCT : OCT obs K L) :
    ∃ O : (i : Fin n) → FiniteStateObserver.{u, 0} obs i,
      (∀ (i : Fin n) (σ : List (obs i)), (O i).observe σ = canonicalObserver obs K L i σ) ∧
      SatisfiesALTOCT obs K L (fun i ↦ (O i).observe) := by
  have hDiff : (L \ K).IsRegular := isRegular_sdiff hL hK
  have hAgent : ∀ i : Fin n, ∃ O : FiniteStateObserver.{u, 0} obs i,
      ∀ σ : List (obs i), O.observe σ = canonicalObserver obs K L i σ := by
    intro i
    obtain ⟨Q₁, _, A₁, hA₁⟩ := isRegular_projLang (S := obs i) hK
    obtain ⟨Q₂, _, A₂, hA₂⟩ := isRegular_projLang (S := obs i) hDiff
    exact ⟨mkProductObserver A₁ A₂, mkProductObserver_observe_eq A₁ A₂ hA₁ hA₂⟩
  choose O hO using hAgent
  refine ⟨O, hO, ?_⟩
  have hEq : (fun i ↦ (O i).observe) = canonicalObserver obs K L := by
    funext i σ
    exact hO i σ
  rw [hEq]
  exact canonicalObserver_satisfiesALTOCT obs hOCT

end Papers.arxiv_2108_04523
