module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_09072.Defs
import Papers.arxiv_1910_09072.BuchiMuller
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
# Concrete `Fin`-Indexed ω-Automata and Streaming ω-String Transducers

This module defines concrete `Fin`-indexed finite representations of deterministic Muller automata
(`FinDMA`), nondeterministic Büchi automata (`FinNBA`), and nondeterministic Büchi streaming
ω-string transducers (`FinNBT`), together with computable Büchi intersection, Muller-to-Büchi
conversion, and decidable Büchi emptiness via finite-graph lasso search.

## Main definitions

* `FinDMA`, `FinNBA`, `FinNBT`: concrete `Fin`-indexed ω-automata and streaming transducers.
* `FinNBA.inter`, `FinDMA.toFinNBA`: Büchi product intersection and DMA-to-NBA conversion.
* `FinNBA.isEmptyBool`: computable lasso-based emptiness decision procedure.

## Main results

* `FinNBA.inter_lang`, `FinDMA.toFinNBA_lang`: exact language preservation.
* `FinNBA.isEmptyBool_iff`, `FinNBA.decidableIsEmpty`: decidability of NBA emptiness.
-/

public section

open Filter Set Cslib

namespace Papers.arxiv_1910_09072

section ConcreteAutomata

/-- Concrete finite-state deterministic Muller automaton (`DMA`) over alphabet `Fin a`. -/
@[ext]
structure FinDMA (a : ℕ) where
  /-- Number of states. -/
  numStates : ℕ
  /-- Initial state. -/
  init : Fin numStates
  /-- Total deterministic transition function. -/
  trans : Fin numStates → Fin a → Fin numStates
  /-- Explicit list of accepting state subsets `𝔽 ⊆ 2^S`. -/
  accSets : List (List (Fin numStates))
  deriving DecidableEq

/-- Concrete finite-state nondeterministic Büchi automaton (`NBA`) over alphabet `Fin a`. -/
@[ext]
structure FinNBA (a : ℕ) where
  /-- Number of states. -/
  numStates : ℕ
  /-- Initial state indicator. -/
  init : Fin numStates → Bool
  /-- Transition relation indicator. -/
  trans : Fin numStates → Fin a → Fin numStates → Bool
  /-- Accepting state indicator. -/
  accept : Fin numStates → Bool

/-- Concrete finite nondeterministic Büchi streaming ω-string transducer (`NBT`) over input
alphabet `Fin a` and output alphabet `Fin b`. -/
structure FinNBT (a b : ℕ) where
  /-- Number of control states. -/
  numStates : ℕ
  /-- Number of string variables. -/
  numVars : ℕ
  /-- Distinguished append-only output variable `f`. -/
  outVar : Fin numVars
  /-- Initial states. -/
  init : List (Fin numStates)
  /-- Accepting states. -/
  accept : List (Fin numStates)
  /-- Explicit finite list of transitions `(s, c, u, s')`. -/
  trans : List (Fin numStates × Fin a × VarUpdate (Fin numVars) (Fin b) × Fin numStates)
  /-- Every transition uses a copyless update. -/
  copyless : ∀ t ∈ trans, t.2.2.1.IsCopyless
  /-- Every transition is append-only on `outVar`. -/
  appendOnly : ∀ t ∈ trans, t.2.2.1.IsAppendOnly outVar

/-- The unique deterministic run of a `FinDMA` on an ω-word `w`. -/
@[expose] def FinDMA.run {a : ℕ} (M : FinDMA a) (w : ωSequence (Fin a)) :
    ωSequence (Fin M.numStates) :=
  ⟨fun n => Nat.rec M.init (fun k q => M.trans q (w k)) n⟩

@[simp]
theorem FinDMA.run_zero {a : ℕ} (M : FinDMA a) (w : ωSequence (Fin a)) :
    M.run w 0 = M.init := by
  rfl

@[simp]
theorem FinDMA.run_succ {a : ℕ} (M : FinDMA a) (w : ωSequence (Fin a)) (k : ℕ) :
    M.run w (k + 1) = M.trans (M.run w k) (w k) := by
  rfl

/-- Acceptance predicate of a `FinDMA`: `Inf(run M w)` equals some listed set in `M.accSets`. -/
@[expose] def FinDMA.Accepts {a : ℕ} (M : FinDMA a) (w : ωSequence (Fin a)) : Prop :=
  ∃ F ∈ M.accSets, (M.run w).infOcc = { q | q ∈ F }

/-- The ω-language recognized by a `FinDMA`. -/
@[expose] def FinDMA.lang {a : ℕ} (M : FinDMA a) : Set (ωSequence (Fin a)) :=
  { w | M.Accepts w }

/-- Run predicate of a `FinNBA`. -/
@[expose] def FinNBA.IsRun {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a))
    (ρ : ωSequence (Fin B.numStates)) : Prop :=
  B.init (ρ 0) = true ∧ ∀ k : ℕ, B.trans (ρ k) (w k) (ρ (k + 1)) = true

/-- Acceptance predicate of a `FinNBA`. -/
@[expose] def FinNBA.Accepts {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a)) : Prop :=
  ∃ ρ : ωSequence (Fin B.numStates), B.IsRun w ρ ∧ ∃ᶠ k in atTop, B.accept (ρ k) = true

/-- The ω-language recognized by a `FinNBA`. -/
@[expose] def FinNBA.lang {a : ℕ} (B : FinNBA a) : Set (ωSequence (Fin a)) :=
  { w | B.Accepts w }

theorem FinNBA.mem_lang {a : ℕ} (B : FinNBA a) {w : ωSequence (Fin a)} :
    w ∈ B.lang ↔ B.Accepts w := Iff.rfl

theorem FinNBA.accepts_iff {a : ℕ} (B : FinNBA a) (w : ωSequence (Fin a)) :
    B.Accepts w ↔
      ∃ ρ : ωSequence (Fin B.numStates),
        B.init (ρ 0) = true ∧ (∀ k, B.trans (ρ k) (w k) (ρ (k + 1)) = true) ∧
        ∃ᶠ k in atTop, B.accept (ρ k) = true := by
  simp only [FinNBA.Accepts, FinNBA.IsRun, and_assoc]

/-- Embed a concrete `FinNBT` into the general `OmegaNBT` carrier of `Defs.lean`. -/
@[expose] def FinNBT.toOmegaNBT {a b : ℕ} (T : FinNBT a b) :
    OmegaNBT (Fin a) (Fin b) (Fin T.numStates) (Fin T.numVars) where
  init := { s | s ∈ T.init }
  updates := { u | ∃ s c s', (s, c, u, s') ∈ T.trans }
  trans s c := { p | (s, c, p.1, p.2) ∈ T.trans }
  outVar := T.outVar
  trans_mem_updates s c _ s' h := ⟨s, c, s', h⟩
  copyless _ := fun ⟨s, c, s', h⟩ => T.copyless (s, c, _, s') h
  appendOnly _ := fun ⟨s, c, s', h⟩ => T.appendOnly (s, c, _, s') h
  accept := { s | s ∈ T.accept }

/-- The relation on ω-strings realized by a `FinNBT`. -/
@[expose] def FinNBT.rel {a b : ℕ} (T : FinNBT a b) :
    Set (ωSequence (Fin a) × ωSequence (Fin b)) :=
  T.toOmegaNBT.rel

/-- Reindex a `FinNBA` along an equivalence `e : α ≃ Fin n`. -/
@[expose] def FinNBA.ofEquiv {a n : ℕ} {α : Type} (e : α ≃ Fin n)
    (init : α → Bool) (trans : α → Fin a → α → Bool) (accept : α → Bool) : FinNBA a where
  numStates := n
  init q := init (e.symm q)
  trans q c q' := trans (e.symm q) c (e.symm q')
  accept q := accept (e.symm q)

theorem FinNBA.ofEquiv_init {a n : ℕ} {α : Type} (e : α ≃ Fin n)
    (init : α → Bool) (trans : α → Fin a → α → Bool) (accept : α → Bool) (q : Fin n) :
    (FinNBA.ofEquiv e init trans accept).init q = init (e.symm q) := rfl

theorem FinNBA.ofEquiv_trans {a n : ℕ} {α : Type} (e : α ≃ Fin n)
    (init : α → Bool) (trans : α → Fin a → α → Bool) (accept : α → Bool)
    (q : Fin n) (c : Fin a) (q' : Fin n) :
    (FinNBA.ofEquiv e init trans accept).trans q c q' = trans (e.symm q) c (e.symm q') := rfl

theorem FinNBA.ofEquiv_accept {a n : ℕ} {α : Type} (e : α ≃ Fin n)
    (init : α → Bool) (trans : α → Fin a → α → Bool) (accept : α → Bool) (q : Fin n) :
    (FinNBA.ofEquiv e init trans accept).accept q = accept (e.symm q) := rfl

theorem FinNBA.accepts_ofEquiv {a n : ℕ} {α : Type} (e : α ≃ Fin n)
    (init : α → Bool) (trans : α → Fin a → α → Bool) (accept : α → Bool)
    (w : ωSequence (Fin a)) :
    (FinNBA.ofEquiv e init trans accept).Accepts w ↔
      ∃ ρ : ωSequence α, init (ρ 0) = true ∧ (∀ k, trans (ρ k) (w k) (ρ (k + 1)) = true) ∧
        ∃ᶠ k in atTop, accept (ρ k) = true := by
  constructor
  · rintro ⟨ρ, ⟨h0, htr⟩, hacc⟩
    exact ⟨⟨fun k => e.symm (ρ k)⟩, h0, htr, hacc⟩
  · rintro ⟨ρ, h0, htr, hacc⟩
    refine ⟨⟨fun k => e (ρ k)⟩, ⟨?_, fun k => ?_⟩, ?_⟩
    · change init (e.symm (e (ρ 0))) = true; simpa using h0
    · change trans (e.symm (e (ρ k))) (w k) (e.symm (e (ρ (k + 1)))) = true; simpa using htr k
    · change ∃ᶠ k in atTop, accept (e.symm (e (ρ k))) = true; simpa using hacc

/-- Any monotone prefix chain whose lengths grow unboundedly converges to a unique ω-word. -/
theorem exists_convergesTo_of_prefix_unbounded {B : Type*} {seq : ℕ → List B}
    (hpref : ∀ n, seq n <+: seq (n + 1)) (hunb : ∀ k, ∃ n, k ≤ (seq n).length) :
    ∃ w' : ωSequence B, ConvergesTo seq w' := by
  classical
  have hmono : ∀ n m, n ≤ m → seq n <+: seq m := by
    intro n m hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => exact List.prefix_refl _
    | succ d ih => exact ih.trans (hpref (n + d))
  have hagree : ∀ n m i (hn : i < (seq n).length) (hm : i < (seq m).length),
      (seq n)[i]'hn = (seq m)[i]'hm := by
    intro n m i hn hm
    rcases le_total n m with hle | hle
    · exact (hmono n m hle).getElem hn
    · exact ((hmono m n hle).getElem hm).symm
  let idx (i : ℕ) : ℕ := Classical.choose (hunb (i + 1))
  have hidx (i : ℕ) : i < (seq (idx i)).length := by
    have h := Classical.choose_spec (hunb (i + 1))
    change i + 1 ≤ (seq (idx i)).length at h
    omega
  let w' : ωSequence B := ⟨fun i => (seq (idx i))[i]'(hidx i)⟩
  refine ⟨w', fun n => ?_, hunb⟩
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hget : (w'.take (seq n).length)[i]'hi2 = w' i := by simp
    rw [hget]
    exact hagree n (idx i) i hi1 (hidx i)

/-- Equivalence between `Bool` and `Fin 2`. -/
@[expose] def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
  invFun k := k.val == 1
  left_inv b := by cases b <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Standard 2-condition Büchi product intersection of two `FinNBA`s. -/
@[expose] def FinNBA.inter {a : ℕ} (B₁ B₂ : FinNBA a) : FinNBA a :=
  let e : (Fin B₁.numStates × Fin B₂.numStates × Bool) ≃ Fin (B₁.numStates * B₂.numStates * 2) :=
    (Equiv.prodAssoc _ _ _).symm.trans
      ((finProdFinEquiv.prodCongr boolEquivFin2).trans finProdFinEquiv)
  FinNBA.ofEquiv e
    (fun s => B₁.init s.1 && B₂.init s.2.1 && !s.2.2)
    (fun s c s' =>
      B₁.trans s.1 c s'.1 && B₂.trans s.2.1 c s'.2.1 &&
        (s'.2.2 == (if s.2.2 then !B₂.accept s.2.1 else B₁.accept s.1)))
    (fun s => s.2.2 && B₂.accept s.2.1)

private def interFlag (p₁ p₂ : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => if interFlag p₁ p₂ k then !p₂ k else p₁ k

theorem FinNBA.inter_lang {a : ℕ} (B₁ B₂ : FinNBA a) :
    (B₁.inter B₂).lang = B₁.lang ∩ B₂.lang := by
  ext w
  change (B₁.inter B₂).Accepts w ↔ B₁.Accepts w ∧ B₂.Accepts w
  rw [FinNBA.inter, FinNBA.accepts_ofEquiv]
  constructor
  · rintro ⟨ρ, h0, htr, hacc⟩
    have h0' : B₁.init (ρ 0).1 = true ∧ B₂.init (ρ 0).2.1 = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0; exact ⟨h0.1.1, h0.1.2⟩
    have htr' : ∀ k, B₁.trans (ρ k).1 (w k) (ρ (k + 1)).1 = true ∧
        B₂.trans (ρ k).2.1 (w k) (ρ (k + 1)).2.1 = true ∧
        (ρ (k + 1)).2.2 = (if (ρ k).2.2 then !B₂.accept (ρ k).2.1 else B₁.accept (ρ k).1) := by
      intro k; have hk := htr k
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      exact ⟨hk.1.1, hk.1.2, hk.2⟩
    refine ⟨⟨⟨fun k => (ρ k).1⟩, ⟨h0'.1, fun k => (htr' k).1⟩, ?_⟩,
      ⟨⟨fun k => (ρ k).2.1⟩, ⟨h0'.2, fun k => (htr' k).2.1⟩, ?_⟩⟩
    · rw [Filter.frequently_atTop] at hacc ⊢
      intro N
      obtain ⟨k₁, hk₁, ha₁⟩ := hacc N
      simp only [Bool.and_eq_true] at ha₁
      have hfalse : (ρ (k₁ + 1)).2.2 = false := by
        rw [(htr' k₁).2.2, ha₁.1, ha₁.2]; rfl
      obtain ⟨k₂, hk₂, ha₂⟩ := hacc (k₁ + 2)
      simp only [Bool.and_eq_true] at ha₂
      have hflip : ∀ d, (ρ (k₁ + 1 + d)).2.2 = true →
          ∃ m, k₁ + 1 ≤ m ∧ m < k₁ + 1 + d ∧ B₁.accept (ρ m).1 = true := by
        intro d
        induction d with
        | zero => intro ht; rw [Nat.add_zero, hfalse] at ht; cases ht
        | succ d ih =>
          intro ht
          cases hb : (ρ (k₁ + 1 + d)).2.2 with
          | true =>
            obtain ⟨m, h1, h2, hm⟩ := ih hb
            exact ⟨m, h1, by omega, hm⟩
          | false =>
            have hstep := (htr' (k₁ + 1 + d)).2.2
            rw [hb] at hstep
            have heq : k₁ + 1 + (d + 1) = k₁ + 1 + d + 1 := by omega
            rw [heq, hstep] at ht
            exact ⟨k₁ + 1 + d, by omega, by omega, by simpa using ht⟩
      obtain ⟨m, hm1, _, hm⟩ := hflip (k₂ - (k₁ + 1)) (by
        have heq : k₁ + 1 + (k₂ - (k₁ + 1)) = k₂ := by omega
        rw [heq]; exact ha₂.1)
      exact ⟨m, by omega, hm⟩
    · rw [Filter.frequently_atTop] at hacc ⊢
      intro N
      obtain ⟨k, hk, ha⟩ := hacc N
      simp only [Bool.and_eq_true] at ha
      exact ⟨k, hk, ha.2⟩
  · rintro ⟨⟨ρ₁, ⟨h0₁, htr₁⟩, hacc₁⟩, ⟨ρ₂, ⟨h0₂, htr₂⟩, hacc₂⟩⟩
    let fl : ℕ → Bool := interFlag (fun n => B₁.accept (ρ₁ n)) (fun n => B₂.accept (ρ₂ n))
    have hfl0 : fl 0 = false := rfl
    have hfl_succ : ∀ k, fl (k + 1) = if fl k then !B₂.accept (ρ₂ k) else B₁.accept (ρ₁ k) :=
      fun _ => rfl
    refine ⟨⟨fun k => (ρ₁ k, ρ₂ k, fl k)⟩, ?_, ?_, ?_⟩
    · change B₁.init (ρ₁ 0) && B₂.init (ρ₂ 0) && !fl 0 = true
      simp [hfl0, h0₁, h0₂]
    · intro k
      change B₁.trans (ρ₁ k) (w k) (ρ₁ (k + 1)) && B₂.trans (ρ₂ k) (w k) (ρ₂ (k + 1)) &&
        (fl (k + 1) == (if fl k then !B₂.accept (ρ₂ k) else B₁.accept (ρ₁ k))) = true
      simp [hfl_succ, htr₁ k, htr₂ k]
    · rw [Filter.frequently_atTop] at hacc₁ hacc₂ ⊢
      intro N
      have hreach_true : ∀ M, ∃ m ≥ M, fl m = true := by
        intro M
        cases hm : fl M with
        | true => exact ⟨M, le_rfl, hm⟩
        | false =>
          obtain ⟨k, hk, hk1⟩ := hacc₁ M
          by_cases hflk : fl k = true
          · exact ⟨k, hk, hflk⟩
          · have hfk : fl k = false := Bool.eq_false_iff.mpr hflk
            refine ⟨k + 1, by omega, ?_⟩
            rw [hfl_succ k, hfk]; simpa using hk1
      obtain ⟨m, hmN, hfm⟩ := hreach_true N
      obtain ⟨k, hkm, hk2⟩ := hacc₂ m
      have hex : ∃ d, B₂.accept (ρ₂ (m + d)) = true := ⟨k - m, by
        have : m + (k - m) = k := by omega
        rwa [this]⟩
      let d₀ := Nat.find hex
      have hd₀_acc : B₂.accept (ρ₂ (m + d₀)) = true := Nat.find_spec hex
      have hfl_stay : ∀ j ≤ d₀, fl (m + j) = true := by
        intro j
        induction j with
        | zero => intro _; simpa using hfm
        | succ j ih =>
          intro hle
          have hj_lt : j < d₀ := by omega
          have hnot : B₂.accept (ρ₂ (m + j)) = false :=
            Bool.eq_false_iff.mpr (Nat.find_min hex hj_lt)
          have hprev := ih (by omega)
          have heq : m + (j + 1) = (m + j) + 1 := by omega
          rw [heq, hfl_succ (m + j), hprev, hnot]; rfl
      refine ⟨m + d₀, by omega, ?_⟩
      change fl (m + d₀) && B₂.accept (ρ₂ (m + d₀)) = true
      simp [hfl_stay d₀ le_rfl, hd₀_acc]

/-- Conversion of a `FinDMA` into an equivalent `FinNBA`. -/
@[expose] noncomputable def FinDMA.toFinNBA {a : ℕ} (M : FinDMA a) : FinNBA a := by
  classical
  let s := M.numStates
  let m := M.accSets.length
  let State := Fin s ⊕ (Fin m × Fin s × (Fin s → Bool))
  let e : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
  let inAcc (i : Fin m) (q : Fin s) : Bool := decide (q ∈ M.accSets[i])
  let fullSeen (i : Fin m) (seen : Fin s → Bool) : Bool :=
    (List.finRange s).all fun r => !inAcc i r || seen r
  exact FinNBA.ofEquiv e
    (fun st => match st with | Sum.inl q => decide (q = M.init) | Sum.inr _ => false)
    (fun st c st' =>
      match st, st' with
      | Sum.inl q, Sum.inl q' => decide (q' = M.trans q c)
      | Sum.inl q, Sum.inr (i, q', seen') =>
          decide (q' = M.trans q c) && inAcc i q' && decide (seen' = fun _ => false)
      | Sum.inr (i, q, seen), Sum.inr (i', q', seen') =>
          decide (i' = i) && decide (q' = M.trans q c) && inAcc i q' &&
            decide (seen' = if fullSeen i seen then (fun r => decide (r = q'))
              else (fun r => seen r || decide (r = q')))
      | Sum.inr _, Sum.inl _ => false)
    (fun st => match st with | Sum.inl _ => false | Sum.inr (i, _, seen) => fullSeen i seen)

theorem FinDMA.toFinNBA_accepts_iff {a : ℕ} (M : FinDMA a) (w : ωSequence (Fin a)) :
    M.toFinNBA.Accepts w ↔
      ∃ ρ : ωSequence (Fin M.numStates ⊕
          (Fin M.accSets.length × Fin M.numStates × (Fin M.numStates → Bool))),
        (match ρ 0 with | Sum.inl q => decide (q = M.init) | Sum.inr _ => false) = true ∧
        (∀ k,
          (match ρ k, ρ (k + 1) with
           | Sum.inl q, Sum.inl q' => decide (q' = M.trans q (w k))
           | Sum.inl q, Sum.inr (i, q', seen') =>
               decide (q' = M.trans q (w k)) && decide (q' ∈ M.accSets[i]) &&
                 decide (seen' = fun _ => false)
           | Sum.inr (i, q, seen), Sum.inr (i', q', seen') =>
               decide (i' = i) && decide (q' = M.trans q (w k)) && decide (q' ∈ M.accSets[i]) &&
                 decide (seen' =
                   if (List.finRange M.numStates).all
                       (fun r => !decide (r ∈ M.accSets[i]) || seen r)
                   then (fun r => decide (r = q'))
                   else (fun r => seen r || decide (r = q')))
           | Sum.inr _, Sum.inl _ => false) = true) ∧
        ∃ᶠ k in atTop,
          (match ρ k with
           | Sum.inl _ => false
           | Sum.inr (i, _, seen) =>
               (List.finRange M.numStates).all
                 (fun r => !decide (r ∈ M.accSets[i]) || seen r)) = true := by
  classical
  unfold FinDMA.toFinNBA
  rw [FinNBA.accepts_ofEquiv]
  refine exists_congr fun ρ => and_congr ?_ (and_congr (forall_congr' fun k => ?_) ?_)
  · cases ρ 0 <;> simp
  · cases ρ k <;> cases ρ (k + 1) <;> simp
  · refine Filter.frequently_congr (Filter.Eventually.of_forall fun k => ?_)
    cases ρ k <;> simp

theorem FinDMA.toFinNBA_lang {a : ℕ} (M : FinDMA a) :
    M.toFinNBA.lang = M.lang := by
  classical
  ext w
  change M.toFinNBA.Accepts w ↔ M.Accepts w
  rw [FinDMA.toFinNBA, FinNBA.accepts_ofEquiv]
  let s := M.numStates
  let m := M.accSets.length
  let inAcc (i : Fin m) (q : Fin s) : Bool := decide (q ∈ M.accSets[i])
  let fullSeen (i : Fin m) (seen : Fin s → Bool) : Bool :=
    (List.finRange s).all fun r => !inAcc i r || seen r
  have hfull_iff : ∀ i seen, fullSeen i seen = true ↔ ∀ r ∈ M.accSets[i], seen r = true := by
    intro i seen
    simp only [fullSeen, inAcc, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro h r hr
      rcases h r with hn | hs
      · exact absurd hr hn
      · exact hs
    · intro h r
      by_cases hr : r ∈ M.accSets[i]
      · exact Or.inr (h r hr)
      · exact Or.inl hr
  constructor
  · rintro ⟨ρ, h0, htr, hacc⟩
    have hproj : ∀ k, (match ρ k with | Sum.inl q => q | Sum.inr (_, q, _) => q) = M.run w k := by
      intro k
      induction k with
      | zero =>
        cases hρ0 : ρ 0 with
        | inl q => simp only [hρ0, decide_eq_true_eq] at h0; exact h0
        | inr _ => simp [hρ0] at h0
      | succ k ih =>
        have hk := htr k
        cases h1 : ρ k with
        | inl q =>
          rw [h1] at ih hk
          cases h2 : ρ (k + 1) with
          | inl q' =>
            simp only [h2, decide_eq_true_eq] at hk
            dsimp only at ih
            rw [FinDMA.run_succ, ← ih]; exact hk
          | inr t =>
            rcases t with ⟨i, q', seen'⟩
            simp only [h2, Bool.and_eq_true, decide_eq_true_eq] at hk
            dsimp only at ih
            rw [FinDMA.run_succ, ← ih]; exact hk.1.1
        | inr t =>
          rcases t with ⟨i, q, seen⟩
          rw [h1] at ih hk
          cases h2 : ρ (k + 1) with
          | inl _ => simp [h2] at hk
          | inr t' =>
            rcases t' with ⟨i', q', seen'⟩
            simp only [h2, Bool.and_eq_true, decide_eq_true_eq] at hk
            dsimp only at ih
            rw [FinDMA.run_succ, ← ih]; exact hk.1.1.2
    rw [Filter.frequently_atTop] at hacc
    obtain ⟨k₀, _, ha₀⟩ := hacc 0
    cases hρk₀ : ρ k₀ with
    | inl _ => simp [hρk₀] at ha₀
    | inr t₀ =>
      rcases t₀ with ⟨i₀, q₀, seen₀⟩
      have hfull₀ : fullSeen i₀ seen₀ = true := by rw [hρk₀] at ha₀; exact ha₀
      have hstay : ∀ k ≥ k₀ + 1, ∃ seen, ρ k = Sum.inr (i₀, M.run w k, seen) ∧
          M.run w k ∈ M.accSets[i₀] := by
        intro k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        clear hk
        induction d with
        | zero =>
          have hstep := htr k₀
          rw [hρk₀] at hstep
          cases h1 : ρ (k₀ + 1) with
          | inl _ => simp [h1] at hstep
          | inr t₁ =>
            rcases t₁ with ⟨i₁, q₁, seen₁⟩
            simp only [h1, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hi1 : i₁ = i₀ := hstep.1.1.1
            subst i₁
            have hq1 : q₁ = M.run w (k₀ + 1) := by have := hproj (k₀ + 1); simpa [h1] using this
            subst q₁
            have hmem : M.run w (k₀ + 1) ∈ M.accSets[i₀] := hstep.1.2
            exact ⟨seen₁, by simp, by simpa using hmem⟩
        | succ d ih =>
          obtain ⟨seen_d, hρd, _⟩ := ih
          have hstep := htr (k₀ + 1 + d)
          rw [hρd] at hstep
          cases h1 : ρ (k₀ + 1 + d + 1) with
          | inl _ => simp [h1] at hstep
          | inr t₁ =>
            rcases t₁ with ⟨i₁, q₁, seen₁⟩
            simp only [h1, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hi1 : i₁ = i₀ := hstep.1.1.1
            subst i₁
            have hq1 : q₁ = M.run w (k₀ + 1 + d + 1) := by
              have := hproj (k₀ + 1 + d + 1); simpa [h1] using this
            subst q₁
            have hmem : M.run w (k₀ + 1 + d + 1) ∈ M.accSets[i₀] := hstep.1.2
            have hadd : k₀ + 1 + (d + 1) = k₀ + 1 + d + 1 := by omega
            rw [hadd]
            exact ⟨seen₁, rfl, hmem⟩
      have hseen_range : ∀ k₁ ≥ k₀, (match ρ k₁ with
          | Sum.inl _ => False | Sum.inr (i, _, seen) => i = i₀ ∧ fullSeen i₀ seen = true) →
          ∀ d, ∃ seen, ρ (k₁ + 1 + d) = Sum.inr (i₀, M.run w (k₁ + 1 + d), seen) ∧
            (∀ r, seen r = true → ∃ j, k₁ + 1 ≤ j ∧ j ≤ k₁ + 1 + d ∧ M.run w j = r) := by
        intro k₁ hk₁ hres d
        induction d with
        | zero =>
          obtain ⟨seen₁, hρ₁, _⟩ := hstay (k₁ + 1) (by omega)
          have hstep := htr k₁
          cases hρk₁ : ρ k₁ with
          | inl _ => rw [hρk₁] at hres; exact hres.elim
          | inr t₁ =>
            rcases t₁ with ⟨i₁, q₁, sn₁⟩
            rw [hρk₁] at hres hstep
            rcases hres with ⟨hi1, hfull₁⟩
            subst i₁
            rw [hρ₁] at hstep
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
            refine ⟨seen₁, hρ₁, fun r hr => ?_⟩
            have hsn : seen₁ = if fullSeen i₀ sn₁ then (fun r => decide (r = M.run w (k₁ + 1)))
                else (fun r => sn₁ r || decide (r = M.run w (k₁ + 1))) := hstep.2
            rw [hsn, hfull₁] at hr
            simp only [↓reduceIte, decide_eq_true_eq] at hr
            exact ⟨k₁ + 1, le_rfl, le_rfl, hr.symm⟩
        | succ d ih =>
          obtain ⟨seen_d, hρd, hbd⟩ := ih
          obtain ⟨seen_n, hρn, _⟩ := hstay (k₁ + 1 + d + 1) (by omega)
          have hstep := htr (k₁ + 1 + d)
          rw [hρd, hρn] at hstep
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
          refine ⟨seen_n, hρn, fun r hr => ?_⟩
          have hsn : seen_n = if fullSeen i₀ seen_d
              then (fun r => decide (r = M.run w (k₁ + 1 + d + 1)))
              else (fun r => seen_d r || decide (r = M.run w (k₁ + 1 + d + 1))) := hstep.2
          rw [hsn] at hr
          split_ifs at hr with hf
          · simp only [decide_eq_true_eq] at hr
            exact ⟨k₁ + 1 + d + 1, by omega, le_rfl, hr.symm⟩
          · simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
            rcases hr with hprev | heq
            · obtain ⟨j, h1, h2, hj⟩ := hbd r hprev
              exact ⟨j, h1, by omega, hj⟩
            · exact ⟨k₁ + 1 + d + 1, by omega, le_rfl, heq.symm⟩
      refine ⟨M.accSets[i₀], List.getElem_mem _, ?_⟩
      ext r
      rw [mem_infOcc_iff_forall_exists_ge, Set.mem_ofPred_eq]
      constructor
      · intro hinf
        obtain ⟨k, hk, hrk⟩ := hinf (k₀ + 1)
        obtain ⟨_, _, hmem⟩ := hstay k hk
        exact hrk ▸ hmem
      · intro hr_mem N
        obtain ⟨k₁, hk₁, ha₁⟩ := hacc (max N k₀)
        have hres₁ : match ρ k₁ with
            | Sum.inl _ => False | Sum.inr (i, _, seen) => i = i₀ ∧ fullSeen i₀ seen = true := by
          by_cases heq : k₁ = k₀
          · subst heq; rw [hρk₀]; exact ⟨rfl, hfull₀⟩
          · obtain ⟨seen₁, hρ₁, _⟩ := hstay k₁ (by omega)
            rw [hρ₁] at ha₁ ⊢; exact ⟨rfl, ha₁⟩
        obtain ⟨k₂, hk₂, ha₂⟩ := hacc (k₁ + 1)
        obtain ⟨seen₂, hρ₂, hbd₂⟩ := hseen_range k₁ (by omega) hres₁ (k₂ - (k₁ + 1))
        have hsub : k₁ + 1 + (k₂ - (k₁ + 1)) = k₂ := by omega
        rw [hsub] at hρ₂ hbd₂
        rw [hρ₂] at ha₂
        have hseen_r : seen₂ r = true := (hfull_iff i₀ seen₂).mp ha₂ r hr_mem
        obtain ⟨j, h1, _, hj⟩ := hbd₂ r hseen_r
        exact ⟨j, by omega, hj⟩
  · rintro ⟨F, hF_mem, hinf_eq⟩
    obtain ⟨i_nat, hi_lt, hi₀_eq⟩ := List.getElem_of_mem hF_mem
    let i₀ : Fin m := ⟨i_nat, hi_lt⟩
    have hi₀_val : M.accSets[i₀] = F := hi₀_eq
    have hev : ∃ N, ∀ k ≥ N, M.run w k ∈ M.accSets[i₀] := by
      have hsub : ∀ q ∉ (M.run w).infOcc, ∃ Mq, ∀ k ≥ Mq, M.run w k ≠ q := by
        intro q hq
        rw [mem_infOcc_iff_forall_exists_ge] at hq
        push Not at hq; exact hq
      let bad := (Finset.univ : Finset (Fin s)).filter fun q => q ∉ (M.run w).infOcc
      choose bound hbound using fun q : bad => hsub q.1 (Finset.mem_filter.mp q.2).2
      refine ⟨Finset.univ.sup bound + 1, fun k hk => ?_⟩
      have hmem_inf : M.run w k ∈ (M.run w).infOcc := by
        by_contra hnot
        have hbad : M.run w k ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        have hle := Finset.le_sup (f := bound) (Finset.mem_univ ⟨M.run w k, hbad⟩)
        exact hbound ⟨M.run w k, hbad⟩ k (by omega) rfl
      rw [hinf_eq, ← hi₀_val] at hmem_inf
      exact hmem_inf
    obtain ⟨N, hN⟩ := hev
    let seenSeq : ℕ → (Fin s → Bool) := fun d =>
      Nat.rec (fun _ => false)
        (fun j sn =>
          if fullSeen i₀ sn then (fun r => decide (r = M.run w (N + 1 + j + 1)))
          else (fun r => sn r || decide (r = M.run w (N + 1 + j + 1)))) d
    have hseen0 : seenSeq 0 = fun _ => false := rfl
    have hseen_succ : ∀ j, seenSeq (j + 1) =
        if fullSeen i₀ (seenSeq j) then (fun r => decide (r = M.run w (N + 1 + j + 1)))
        else (fun r => seenSeq j r || decide (r = M.run w (N + 1 + j + 1))) := fun _ => rfl
    let ρ : ωSequence (Fin s ⊕ (Fin m × Fin s × (Fin s → Bool))) :=
      ⟨fun k => if k ≤ N then Sum.inl (M.run w k)
        else Sum.inr (i₀, M.run w k, seenSeq (k - (N + 1)))⟩
    refine ⟨ρ, ?_, ?_, ?_⟩
    · simp [ρ]
    · intro k
      by_cases h1 : k + 1 ≤ N
      · have h0 : k ≤ N := by omega
        simp [ρ, h0, h1]
      · by_cases h0 : k ≤ N
        · have hsub : k + 1 - (N + 1) = 0 := by omega
          have hρk : ρ k = Sum.inl (M.run w k) := by
            change (if k ≤ N then _ else _) = _; simp [h0]
          have hρk1 : ρ (k + 1) = Sum.inr (i₀, M.run w (k + 1), fun _ => false) := by
            change (if k + 1 ≤ N then _ else _) = _; simp [h1, hsub, hseen0]
          rw [hρk, hρk1]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨rfl, hN (k + 1) (by omega)⟩, rfl⟩
        · have hsub : k + 1 - (N + 1) = (k - (N + 1)) + 1 := by omega
          have hadd : N + 1 + (k - (N + 1)) + 1 = k + 1 := by omega
          have hρk : ρ k = Sum.inr (i₀, M.run w k, seenSeq (k - (N + 1))) := by
            change (if k ≤ N then _ else _) = _; simp [h0]
          have hρk1 : ρ (k + 1) = Sum.inr (i₀, M.run w (k + 1), seenSeq ((k - (N + 1)) + 1)) := by
            change (if k + 1 ≤ N then _ else _) = _; simp [h1, hsub]
          rw [hρk, hρk1]
          simp only [Bool.and_eq_true, decide_eq_true_eq, hseen_succ, hadd]
          exact ⟨⟨⟨trivial, rfl⟩, hN (k + 1) (by omega)⟩, rfl⟩
    · rw [Filter.frequently_atTop]
      intro K
      by_contra hno
      push Not at hno
      let d₀ := max K (N + 1) - (N + 1)
      have hnot_full : ∀ d ≥ d₀, fullSeen i₀ (seenSeq d) = false := by
        intro d hd
        have h := hno (N + 1 + d) (by omega)
        have hgt : ¬ N + 1 + d ≤ N := by omega
        have hsub : N + 1 + d - (N + 1) = d := by omega
        have hρd : ρ (N + 1 + d) = Sum.inr (i₀, M.run w (N + 1 + d), seenSeq d) := by
          change (if N + 1 + d ≤ N then _ else _) = _; simp [hgt, hsub]
        rw [hρd] at h
        exact Bool.eq_false_iff.mpr h
      have hmono : ∀ d ≥ d₀, ∀ r, seenSeq d r = true → seenSeq (d + 1) r = true := by
        intro d hd r hr
        rw [hseen_succ d, hnot_full d hd]; simp [hr]
      have hmono_le : ∀ d₁ d₂, d₀ ≤ d₁ → d₁ ≤ d₂ → ∀ r, seenSeq d₁ r = true →
          seenSeq d₂ r = true := by
        intro d₁ d₂ h1 h2 r hr
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h2
        clear h2
        induction c with
        | zero => exact hr
        | succ c ih => exact hmono (d₁ + c) (by omega) r ih
      have hhit : ∀ r ∈ M.accSets[i₀], ∃ d ≥ d₀, seenSeq d r = true := by
        intro r hr
        have hr_inf : r ∈ (M.run w).infOcc := by rw [hinf_eq, ← hi₀_val]; exact hr
        obtain ⟨n, hn, hrn⟩ := exists_ge_of_mem_infOcc hr_inf (N + 1 + d₀ + 1)
        let d := n - (N + 1)
        have hd_pred : d - 1 ≥ d₀ := by omega
        refine ⟨d, by omega, ?_⟩
        have heq : d = (d - 1) + 1 := by omega
        rw [heq, hseen_succ (d - 1), hnot_full (d - 1) hd_pred]
        have hadd : N + 1 + (d - 1) + 1 = n := by omega
        simp [hadd, hrn]
      choose idx hidx using fun r : { r : Fin s // r ∈ M.accSets[i₀] } => hhit r.1 r.2
      let D := max d₀ (Finset.univ.sup idx)
      have hfullD : fullSeen i₀ (seenSeq D) = true := by
        rw [hfull_iff]
        intro r hr
        have hle1 : d₀ ≤ idx ⟨r, hr⟩ := (hidx ⟨r, hr⟩).1
        have hle2 : idx ⟨r, hr⟩ ≤ D :=
          le_trans
            (Finset.le_sup (f := idx)
              (Finset.mem_univ (⟨r, hr⟩ : { r : Fin s // r ∈ M.accSets[i₀] })))
            (le_max_right _ _)
        exact hmono_le _ D hle1 hle2 r (hidx ⟨r, hr⟩).2
      have hfalseD := hnot_full D (le_max_left _ _)
      rw [hfullD] at hfalseD; cases hfalseD

/-- One-step unlabeled graph adjacency of a `FinNBA`. -/
@[expose] def FinNBA.stepEdge {a : ℕ} (B : FinNBA a) (p q : Fin B.numStates) : Bool :=
  (List.finRange a).any fun c => B.trans p c q

/-- Reflexive-transitive reachability within `k` steps in a `FinNBA`. -/
@[expose] def FinNBA.reachMat {a : ℕ} (B : FinNBA a) :
    ℕ → Fin B.numStates → Fin B.numStates → Bool
  | 0, p, q => decide (p = q)
  | k + 1, p, q =>
      B.reachMat k p q ||
        (List.finRange B.numStates).any fun r => B.reachMat k p r && B.stepEdge r q

/-- Nonempty reachability (`≥ 1` step) in a `FinNBA`. -/
@[expose] def FinNBA.reachPlus {a : ℕ} (B : FinNBA a) (p q : Fin B.numStates) : Bool :=
  (List.finRange B.numStates).any fun r => B.stepEdge p r && B.reachMat B.numStates r q

/-- Computable emptiness test for a `FinNBA` via lasso existence. -/
@[expose] def FinNBA.isEmptyBool {a : ℕ} (B : FinNBA a) : Bool :=
  !((List.finRange B.numStates).any fun q₀ =>
      B.init q₀ && (List.finRange B.numStates).any fun q =>
        B.accept q && B.reachMat B.numStates q₀ q && B.reachPlus q q)

private theorem FinNBA.reachMat_iff_exists_word {a : ℕ} (B : FinNBA a) :
    ∀ (k : ℕ) (p q : Fin B.numStates),
      B.reachMat k p q = true ↔
        ∃ (u : List (Fin a)) (ρ : Fin (u.length + 1) → Fin B.numStates),
          u.length ≤ k ∧ ρ 0 = p ∧ ρ (Fin.last u.length) = q ∧
          ∀ i : Fin u.length, B.trans (ρ i.castSucc) u[i] (ρ i.succ) = true := by
  intro k
  induction k with
  | zero =>
    intro p q
    simp only [FinNBA.reachMat, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨[], fun _ => p, le_rfl, rfl, rfl, fun i => Fin.elim0 i⟩
    · rintro ⟨u, ρ, hlen, h0, hlast, _⟩
      have hu : u = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hu; exact h0.symm.trans hlast
  | succ k ih =>
    intro p q
    simp only [FinNBA.reachMat, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, FinNBA.stepEdge]
    constructor
    · rintro (h | ⟨r, hr, c, htr⟩)
      · obtain ⟨u, ρ, hlen, h0, hlast, hstep⟩ := (ih p q).mp h
        exact ⟨u, ρ, Nat.le_succ_of_le hlen, h0, hlast, hstep⟩
      · obtain ⟨u, ρ, hlen, h0, hlast, hstep⟩ := (ih p r).mp hr
        let u' := u ++ [c]
        have hlen' : u'.length = u.length + 1 := by simp [u']
        let ρ' : Fin (u'.length + 1) → Fin B.numStates := fun i =>
          if h : i.val ≤ u.length then ρ ⟨i.val, Nat.lt_succ_of_le h⟩ else q
        refine ⟨u', ρ', by omega, ?_, ?_, fun i => ?_⟩
        · simp [ρ', h0]
        · have hnot : ¬ u'.length ≤ u.length := by omega
          simp [ρ', hnot]
        · by_cases hi : i.val < u.length
          · have hle1 : i.val ≤ u.length := by omega
            have hle2 : i.val + 1 ≤ u.length := by omega
            have hu_get : u'[i] = u[i.val]'hi := List.getElem_append_left hi
            simp only [ρ', Fin.val_castSucc, hle1, ↓reduceDIte, Fin.val_succ, hle2, hu_get]
            exact hstep ⟨i.val, hi⟩
          · have hieq : i.val = u.length := by have := i.isLt; omega
            have hle1 : i.val ≤ u.length := by omega
            have hnot2 : ¬ i.val + 1 ≤ u.length := by omega
            have hu_get : u'[i] = c := by simp [u', hieq]
            simp only [ρ', Fin.val_castSucc, hle1, ↓reduceDIte, Fin.val_succ, hnot2, hu_get]
            have hlast_eq : (⟨i.val, Nat.lt_succ_of_le hle1⟩ : Fin (u.length + 1)) =
                Fin.last u.length := Fin.ext hieq
            rw [hlast_eq, hlast]; exact htr
    · rintro ⟨u, ρ, hlen, h0, hlast, hstep⟩
      by_cases hle : u.length ≤ k
      · exact Or.inl ((ih p q).mpr ⟨u, ρ, hle, h0, hlast, hstep⟩)
      · have hpos : 0 < u.length := by omega
        let u' := u.dropLast
        have hu'_len : u'.length = u.length - 1 := List.length_dropLast
        let r := ρ ⟨u'.length, by omega⟩
        right
        refine ⟨r, (ih p r).mpr ⟨u', fun i => ρ ⟨i.val, by omega⟩, by omega, h0, rfl, fun i => ?_⟩,
          u[u'.length]'(by omega), ?_⟩
        · have hu'_get : u'[i] = u[i.val]'(by have := i.isLt; omega) :=
            List.getElem_dropLast (by have := i.isLt; omega)
          rw [hu'_get]
          exact hstep ⟨i.val, by have := i.isLt; omega⟩
        · have hlast' : (⟨u'.length + 1, by omega⟩ : Fin (u.length + 1)) = Fin.last u.length :=
            Fin.ext (by simp; omega)
          rw [← hlast, ← hlast']
          exact hstep ⟨u'.length, by omega⟩

private theorem FinNBA.reachMat_trim {a : ℕ} (B : FinNBA a) (p q : Fin B.numStates)
    (u : List (Fin a)) (ρ : Fin (u.length + 1) → Fin B.numStates)
    (h0 : ρ 0 = p) (hlast : ρ (Fin.last u.length) = q)
    (hstep : ∀ i : Fin u.length, B.trans (ρ i.castSucc) u[i] (ρ i.succ) = true) :
    B.reachMat B.numStates p q = true := by
  suffices h : ∀ n (u : List (Fin a)), u.length = n →
      ∀ (ρ : Fin (u.length + 1) → Fin B.numStates),
        ρ 0 = p → ρ (Fin.last u.length) = q →
        (∀ i : Fin u.length, B.trans (ρ i.castSucc) u[i] (ρ i.succ) = true) →
        B.reachMat B.numStates p q = true from h u.length u rfl ρ h0 hlast hstep
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu ρ h0 hlast hstep
    by_cases hle : u.length ≤ B.numStates
    · exact (B.reachMat_iff_exists_word B.numStates p q).mpr ⟨u, ρ, hle, h0, hlast, hstep⟩
    · have hcard : Fintype.card (Fin B.numStates) < Fintype.card (Fin (u.length + 1)) := by
        simp; omega
      obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt ρ hcard
      wlog hlt : i₁.val < i₂.val generalizing i₁ i₂
      · exact this i₂ i₁ hne.symm heq.symm (by have := Fin.val_ne_of_ne hne; omega)
      let u' := u.take i₁.val ++ u.drop i₂.val
      have hu'_len : u'.length = i₁.val + (u.length - i₂.val) := by
        simp [u', Nat.min_eq_left (by omega : i₁.val ≤ u.length)]
      have hlt_n : u'.length < n := by omega
      let ρ' : Fin (u'.length + 1) → Fin B.numStates := fun j =>
        if h : j.val < i₁.val then ρ ⟨j.val, by omega⟩
        else ρ ⟨i₂.val + (j.val - i₁.val), by omega⟩
      refine ih u'.length hlt_n u' rfl ρ' ?_ ?_ fun j => ?_
      · dsimp only [ρ']
        split_ifs with h
        · exact h0
        · have hi1 : i₁.val = 0 := by change ¬ (0 : ℕ) < i₁.val at h; omega
          simp only [Fin.val_zero]
          have h0eq : (⟨i₂.val + (0 - i₁.val), by omega⟩ : Fin (u.length + 1)) = i₂ :=
            Fin.ext (by simp [hi1])
          rw [h0eq, ← heq]
          have h1eq : i₁ = 0 := Fin.ext hi1
          rw [h1eq]; exact h0
      · dsimp only [ρ']
        have hnot : ¬ u'.length < i₁.val := by omega
        simp only [Fin.val_last, hnot, ↓reduceDIte]
        have heq_last : (⟨i₂.val + (u'.length - i₁.val), by omega⟩ : Fin (u.length + 1)) =
            Fin.last u.length := Fin.ext (by simp; omega)
        rw [heq_last]; exact hlast
      · by_cases hj : j.val < i₁.val
        · have hu'_j : u'[j] = u[j.val]'(by omega) := by
            change (u.take i₁.val ++ u.drop i₂.val)[j.val] = u[j.val]'(by omega)
            rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          rw [hu'_j]
          dsimp only [ρ']
          simp only [Fin.val_castSucc, hj, ↓reduceDIte, Fin.val_succ]
          split_ifs with hj1
          · exact hstep ⟨j.val, by omega⟩
          · have hj_eq : j.val + 1 = i₁.val := by omega
            have hi2_eq : (⟨i₂.val + (j.val + 1 - i₁.val), by omega⟩ : Fin (u.length + 1)) = i₂ :=
              Fin.ext (by simp [hj_eq])
            rw [hi2_eq, ← heq]
            have hsucc_eq : (⟨j.val, by omega⟩ : Fin u.length).succ = i₁ :=
              Fin.ext (by simp [hj_eq])
            have hst := hstep ⟨j.val, by omega⟩
            rwa [hsucc_eq] at hst
        · have hu'_j : u'[j] = u[i₂.val + (j.val - i₁.val)]'(by omega) := by
            change (u.take i₁.val ++ u.drop i₂.val)[j.val] =
              u[i₂.val + (j.val - i₁.val)]'(by omega)
            rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            simp only [List.length_take, Nat.min_eq_left (by omega : i₁.val ≤ u.length)]
          rw [hu'_j]
          dsimp only [ρ']
          have hnot1 : ¬ j.val < i₁.val := hj
          have hnot2 : ¬ j.val + 1 < i₁.val := by omega
          simp only [Fin.val_castSucc, hnot1, ↓reduceDIte, Fin.val_succ, hnot2]
          have hadd : i₂.val + (j.val + 1 - i₁.val) = i₂.val + (j.val - i₁.val) + 1 := by omega
          have heq2 : (⟨i₂.val + (j.val + 1 - i₁.val), by omega⟩ : Fin (u.length + 1)) =
              (⟨i₂.val + (j.val - i₁.val), by omega⟩ : Fin u.length).succ :=
            Fin.ext (by simp [hadd])
          rw [heq2]; exact hstep ⟨i₂.val + (j.val - i₁.val), by omega⟩

theorem FinNBA.isEmptyBool_iff {a : ℕ} (B : FinNBA a) :
    B.isEmptyBool = true ↔ B.lang = ∅ := by
  simp only [FinNBA.isEmptyBool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, not_exists]
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hno w ⟨ρ, ⟨h0, htr⟩, hacc⟩
    have hfreq : ∃ᶠ k in atTop, ρ k ∈ { q | B.accept q = true } := hacc
    obtain ⟨q, hqacc, hqinf⟩ := ωSequence.frequently_in_finite_type.mp hfreq
    obtain ⟨k₁, _, hk₁⟩ := exists_ge_of_mem_infOcc hqinf 0
    obtain ⟨k₂, hk₂, hk₂q⟩ := exists_ge_of_mem_infOcc hqinf (k₁ + 1)
    have hreach1 : B.reachMat B.numStates (ρ 0) q = true :=
      B.reachMat_trim (ρ 0) q (w.take k₁) (fun i => ρ i.val) rfl
        (by simp [hk₁]) (fun i => by simp [htr i.val])
    have hreach2 : B.reachPlus q q = true := by
      simp only [FinNBA.reachPlus, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        FinNBA.stepEdge]
      refine ⟨ρ (k₁ + 1), ⟨w k₁, hk₁ ▸ htr k₁⟩, ?_⟩
      let u := (List.range (k₂ - (k₁ + 1))).map fun j => w (k₁ + 1 + j)
      exact B.reachMat_trim (ρ (k₁ + 1)) q u (fun i => ρ (k₁ + 1 + i.val)) rfl
        (by
          have heq : k₁ + 1 + u.length = k₂ := by simp [u]; omega
          simp [heq, hk₂q])
        (fun i => by
          have hu_i : u[i] = w (k₁ + 1 + i.val) := by simp [u]
          rw [hu_i]
          have hadd : k₁ + 1 + (i.val + 1) = k₁ + 1 + i.val + 1 := by omega
          simpa [hadd] using htr (k₁ + 1 + i.val))
    exact hno (ρ 0) ⟨h0, q, ⟨hqacc, hreach1⟩, hreach2⟩
  · intro hempty q₀ ⟨hq₀, q, ⟨hqacc, hreach1⟩, hreach2⟩
    obtain ⟨u₁, ρ₁, _, h10, h1last, h1step⟩ :=
      (B.reachMat_iff_exists_word B.numStates q₀ q).mp hreach1
    simp only [FinNBA.reachPlus, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      FinNBA.stepEdge] at hreach2
    obtain ⟨r, ⟨c₀, htr0⟩, hreach_rq⟩ := hreach2
    obtain ⟨u₂, ρ₂, _, h20, h2last, h2step⟩ :=
      (B.reachMat_iff_exists_word B.numStates r q).mp hreach_rq
    let cyc := c₀ :: u₂
    have hcyc_pos : 0 < cyc.length := by simp [cyc]
    let ρcyc : Fin (cyc.length + 1) → Fin B.numStates := fun i =>
      if h : i.val = 0 then q else ρ₂ ⟨i.val - 1, by have := i.isLt; simp [cyc] at this ⊢; omega⟩
    have hρcyc_step :
        ∀ i : Fin cyc.length, B.trans (ρcyc i.castSucc) cyc[i] (ρcyc i.succ) = true := by
      rintro ⟨v, hv⟩
      cases v with
      | zero =>
        have h0c : ρcyc (⟨0, hv⟩ : Fin cyc.length).castSucc = q := rfl
        have h1c : ρcyc (⟨0, hv⟩ : Fin cyc.length).succ = r := by
          change (if h : 1 = 0 then q else ρ₂ ⟨0, _⟩) = r; exact h20
        have hc : cyc[(⟨0, hv⟩ : Fin cyc.length)] = c₀ := rfl
        rw [h0c, h1c, hc]; exact htr0
      | succ j =>
        have hjlt : j < u₂.length := by simp [cyc] at hv; omega
        have h0c : ρcyc (⟨j + 1, hv⟩ : Fin cyc.length).castSucc = ρ₂ ⟨j, by omega⟩ := by
          simp [ρcyc]
        have h1c : ρcyc (⟨j + 1, hv⟩ : Fin cyc.length).succ = ρ₂ ⟨j + 1, by omega⟩ := by
          simp [ρcyc]
        have hc : cyc[(⟨j + 1, hv⟩ : Fin cyc.length)] = u₂[j]'hjlt := rfl
        rw [h0c, h1c, hc]; exact h2step ⟨j, hjlt⟩
    let w : ωSequence (Fin a) := ⟨fun n =>
      if h : n < u₁.length then u₁[n]'h
      else cyc[(n - u₁.length) % cyc.length]'(Nat.mod_lt _ hcyc_pos)⟩
    let ρ : ωSequence (Fin B.numStates) := ⟨fun n =>
      if h : n < u₁.length then ρ₁ ⟨n, by omega⟩
      else ρcyc ⟨(n - u₁.length) % cyc.length,
        by have := Nat.mod_lt (n - u₁.length) hcyc_pos; omega⟩⟩
    refine hempty w ⟨ρ, ⟨?_, fun k => ?_⟩, ?_⟩
    · change B.init (if h : 0 < u₁.length then ρ₁ ⟨0, by omega⟩
        else ρcyc ⟨(0 - u₁.length) % cyc.length, _⟩) = true
      split_ifs with h
      · exact h10.symm ▸ hq₀
      · have hu1 : u₁.length = 0 := by omega
        have h0q : q₀ = q := by
          have hlast0 : (Fin.last u₁.length : Fin (u₁.length + 1)) = 0 := Fin.ext hu1
          rw [← h10, ← h1last, hlast0]
        simp only [ρcyc, Nat.zero_sub, Nat.zero_mod, ↓reduceDIte]
        rwa [← h0q]
    · by_cases h1 : k + 1 < u₁.length
      · have h0 : k < u₁.length := by omega
        have hrk : ρ k = ρ₁ ⟨k, by omega⟩ := by simp [ρ, h0]
        have hrk1 : ρ (k + 1) = ρ₁ ⟨k + 1, by omega⟩ := by simp [ρ, h1]
        have hwk : w k = u₁[k]'h0 := by simp [w, h0]
        rw [hrk, hrk1, hwk]; exact h1step ⟨k, h0⟩
      · by_cases h0 : k < u₁.length
        · have hk : k + 1 = u₁.length := by omega
          have hrk : ρ k = ρ₁ ⟨k, by omega⟩ := by simp [ρ, h0]
          have hrk1 : ρ (k + 1) = q := by
            change (if h : k + 1 < u₁.length then _ else _) = q
            rw [hk]; simp [ρcyc]
          have hwk : w k = u₁[k]'h0 := by simp [w, h0]
          rw [hrk, hrk1, hwk]
          have hlast_eq : (⟨k, h0⟩ : Fin u₁.length).succ = Fin.last u₁.length := Fin.ext hk
          rw [← h1last, ← hlast_eq]; exact h1step ⟨k, h0⟩
        · let d := k - u₁.length
          have hd1 : k + 1 - u₁.length = d + 1 := by omega
          let idx : Fin cyc.length := ⟨d % cyc.length, Nat.mod_lt _ hcyc_pos⟩
          have hrk : ρ k = ρcyc idx.castSucc := by simp [ρ, h0, idx, d]
          have hwk : w k = cyc[idx] := by simp [w, h0, idx, d]
          have hst := hρcyc_step idx
          by_cases hwrap : d % cyc.length + 1 = cyc.length
          · have hmod : (d + 1) % cyc.length = 0 := by
              rw [Nat.add_mod]
              by_cases h1c : cyc.length = 1
              · rw [h1c]; omega
              · rw [Nat.mod_eq_of_lt (by omega : 1 < cyc.length), hwrap, Nat.mod_self]
            have hrk1 : ρ (k + 1) = q := by
              change (if h : k + 1 < u₁.length then _ else _) = q
              simp only [h1, ↓reduceDIte, hd1, hmod, ρcyc]
            have hlast_cyc : ρcyc idx.succ = q := by
              have hval : idx.succ.val = cyc.length := hwrap
              simp only [ρcyc, hval, Nat.ne_of_gt hcyc_pos, ↓reduceDIte]
              have hcast : (⟨cyc.length - 1, by simp [cyc]⟩ : Fin (u₂.length + 1)) =
                  Fin.last u₂.length := Fin.ext (by simp [cyc])
              rw [hcast]; exact h2last
            rw [hrk, hwk, hrk1, ← hlast_cyc]; exact hst
          · have hmod : (d + 1) % cyc.length = d % cyc.length + 1 := by
              have hlt : d % cyc.length + 1 < cyc.length := by
                have := Nat.mod_lt d hcyc_pos; omega
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < cyc.length), Nat.mod_eq_of_lt hlt]
            have hrk1 : ρ (k + 1) = ρcyc idx.succ := by
              change (if h : k + 1 < u₁.length then _ else _) = _
              simp only [h1, ↓reduceDIte, hd1, hmod]
              congr 1
            rw [hrk, hwk, hrk1]; exact hst
    · rw [Filter.frequently_atTop]
      intro M
      let k := u₁.length + M * cyc.length
      refine ⟨k, by have : M ≤ M * cyc.length := Nat.le_mul_of_pos_right M hcyc_pos; omega, ?_⟩
      have hnot : ¬ k < u₁.length := by omega
      have hrk : ρ k = q := by
        change (if h : k < u₁.length then _ else _) = q
        simp only [hnot, ↓reduceDIte, k, Nat.add_sub_cancel_left, Nat.mul_mod_left, ρcyc]
      rw [hrk]; exact hqacc

/-- Emptiness of a `FinNBA` is decidable. -/
instance FinNBA.decidableIsEmpty {a : ℕ} (B : FinNBA a) : Decidable (B.lang = ∅) :=
  decidable_of_iff (B.isEmptyBool = true) B.isEmptyBool_iff

end ConcreteAutomata

end Papers.arxiv_1910_09072
