module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Esparza, Vincent Fischer, "Runtime
   Verification for LTL in Stochastic Systems", arXiv:2508.07963,
   https://arxiv.org/abs/2508.07963. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Languages.OmegaLanguage
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Linear Temporal Logic and Deterministic Rabin Automata

This module formalizes the syntax and semantics of Linear Temporal Logic (LTL) and Deterministic
Rabin Automata (DRA) from Section 2 of Esparza and Fischer, *Runtime Verification for LTL in
Stochastic Systems* (`arXiv:2508.07963`, `main.tex:364-400`).

## Main definitions

* `Papers.arxiv_2508_07963.LTLFormula`: LTL formulas over atomic propositions `AP`.
* `Papers.arxiv_2508_07963.LTLFormula.SatWord` and `LTLFormula.Sat`: satisfaction on infinite
  words over `2^AP` and infinite state traces `ℕ → S`.
* `Papers.arxiv_2508_07963.DRA`: Deterministic Rabin Automata extending `Cslib.Automata.DA`,
  equipped with a `Cslib.Automata.ωAcceptor` instance.
* `Papers.arxiv_2508_07963.DRA.IsEmptyState` and `DRA.IsUniversalState`: empty and universal
  automaton states (`main.tex:755-757`).

## Main results

* `Papers.arxiv_2508_07963.DRA.accepts_iff_infOcc`: for finite-state DRAs, Rabin acceptance is
  characterized by the set of infinitely often visited states `Cslib.ωSequence.infOcc`.
* `Papers.arxiv_2508_07963.DRA.accepts_drop_iff`: Rabin acceptance is invariant under shifting
  an infinite run by any finite prefix.
-/

public section

namespace Papers.arxiv_2508_07963

open Filter Set Cslib Cslib.Automata Cslib.ωSequence

/-! ### Linear Temporal Logic (Section 2, `main.tex:364-389`) -/

/-- Formulas of Linear Temporal Logic (LTL) over a type `AP` of atomic propositions
(`main.tex:364-370`). -/
inductive LTLFormula (AP : Type*) : Type _
  /-- Atomic proposition. -/
  | atom (p : AP)
  /-- Logical negation. -/
  | not (φ : LTLFormula AP)
  /-- Logical conjunction. -/
  | and (φ ψ : LTLFormula AP)
  /-- Logical disjunction. -/
  | or (φ ψ : LTLFormula AP)
  /-- Next operator `X φ`. -/
  | next (φ : LTLFormula AP)
  /-- Strong until operator `φ U ψ`. -/
  | strongUntil (φ ψ : LTLFormula AP)
  deriving DecidableEq

namespace LTLFormula

variable {AP : Type*} {S : Type*}

/-- Syntactic length (number of AST nodes) of an LTL formula. -/
@[expose] def length : LTLFormula AP → ℕ
  | atom _ => 1
  | not φ => 1 + φ.length
  | and φ ψ => 1 + φ.length + ψ.length
  | or φ ψ => 1 + φ.length + ψ.length
  | next φ => 1 + φ.length
  | strongUntil φ ψ => 1 + φ.length + ψ.length

@[simp] theorem length_atom (p : AP) : (atom p).length = 1 := rfl
@[simp] theorem length_not (φ : LTLFormula AP) : (not φ).length = 1 + φ.length := rfl
@[simp] theorem length_and (φ ψ : LTLFormula AP) :
    (and φ ψ).length = 1 + φ.length + ψ.length := rfl
@[simp] theorem length_or (φ ψ : LTLFormula AP) :
    (or φ ψ).length = 1 + φ.length + ψ.length := rfl
@[simp] theorem length_next (φ : LTLFormula AP) : (next φ).length = 1 + φ.length := rfl
@[simp] theorem length_strongUntil (φ ψ : LTLFormula AP) :
    (strongUntil φ ψ).length = 1 + φ.length + ψ.length := rfl

/-- Every LTL formula has positive length. -/
theorem length_pos (φ : LTLFormula AP) : 0 < φ.length := by
  cases φ <;> simp [length]

/-- Tautology abbreviation `true := P ∨ ¬P` (`main.tex:387`). -/
@[expose] def tt (p : AP) : LTLFormula AP := .or (.atom p) (.not (.atom p))

/-- Contradiction abbreviation `false := ¬true` (`main.tex:387`). -/
@[expose] def ff (p : AP) : LTLFormula AP := .not (.tt p)

/-- Eventually operator `F φ := true U φ` (`main.tex:388`). -/
@[expose] def eventually (p : AP) (φ : LTLFormula AP) : LTLFormula AP := .strongUntil (.tt p) φ

/-- Always operator `G φ := ¬F ¬φ` (`main.tex:388`). -/
@[expose] def always (p : AP) (φ : LTLFormula AP) : LTLFormula AP := .not (.eventually p (.not φ))

/-- Satisfaction of an LTL formula on an infinite word over `2^AP` (`Set AP`). -/
@[expose] def SatWord : LTLFormula AP → ωSequence (Set AP) → Prop
  | atom p, w => p ∈ w 0
  | not φ, w => ¬ SatWord φ w
  | and φ ψ, w => SatWord φ w ∧ SatWord ψ w
  | or φ ψ, w => SatWord φ w ∨ SatWord ψ w
  | next φ, w => SatWord φ (w.drop 1)
  | strongUntil φ ψ, w => ∃ k : ℕ, SatWord ψ (w.drop k) ∧ ∀ j < k, SatWord φ (w.drop j)

@[simp] theorem satWord_atom (p : AP) (w : ωSequence (Set AP)) :
    (atom p).SatWord w ↔ p ∈ w 0 := Iff.rfl

@[simp] theorem satWord_not (φ : LTLFormula AP) (w : ωSequence (Set AP)) :
    (not φ).SatWord w ↔ ¬ φ.SatWord w := Iff.rfl

theorem satWord_and (φ ψ : LTLFormula AP) (w : ωSequence (Set AP)) :
    (and φ ψ).SatWord w ↔ φ.SatWord w ∧ ψ.SatWord w := Iff.rfl

theorem satWord_or (φ ψ : LTLFormula AP) (w : ωSequence (Set AP)) :
    (or φ ψ).SatWord w ↔ φ.SatWord w ∨ ψ.SatWord w := Iff.rfl

@[simp] theorem satWord_next (φ : LTLFormula AP) (w : ωSequence (Set AP)) :
    (next φ).SatWord w ↔ φ.SatWord (w.drop 1) := Iff.rfl

theorem satWord_strongUntil (φ ψ : LTLFormula AP) (w : ωSequence (Set AP)) :
    (strongUntil φ ψ).SatWord w ↔
      ∃ k : ℕ, ψ.SatWord (w.drop k) ∧ ∀ j < k, φ.SatWord (w.drop j) :=
  Iff.rfl

@[simp] theorem satWord_tt (p : AP) (w : ωSequence (Set AP)) : (tt p).SatWord w := by
  by_cases hp : p ∈ w 0
  · exact Or.inl hp
  · exact Or.inr hp

@[simp] theorem not_satWord_ff (p : AP) (w : ωSequence (Set AP)) : ¬ (ff p).SatWord w :=
  fun h => h (satWord_tt p w)

theorem satWord_eventually (p : AP) (φ : LTLFormula AP) (w : ωSequence (Set AP)) :
    (eventually p φ).SatWord w ↔ ∃ k : ℕ, φ.SatWord (w.drop k) := by
  constructor
  · rintro ⟨k, hk, _⟩; exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k, hk, fun j _ => satWord_tt p (w.drop j)⟩

theorem satWord_always (p : AP) (φ : LTLFormula AP) (w : ωSequence (Set AP)) :
    (always p φ).SatWord w ↔ ∀ k : ℕ, φ.SatWord (w.drop k) := by
  simp only [always, satWord_not, satWord_eventually, not_exists, not_not]

/-- The ω-language over `2^AP` recognized by an LTL formula. -/
def wordLanguage (φ : LTLFormula AP) : ωLanguage (Set AP) :=
  ⟨{ w | φ.SatWord w }⟩

@[simp] theorem mem_wordLanguage (φ : LTLFormula AP) (w : ωSequence (Set AP)) :
    w ∈ φ.wordLanguage ↔ φ.SatWord w := by rfl

/-- The set of atomic propositions holding at state `s` under interpretation `interp`. -/
def labelOf (interp : AP → Set S) (s : S) : Set AP :=
  { p | s ∈ interp p }

@[simp] theorem mem_labelOf (interp : AP → Set S) (s : S) (p : AP) :
    p ∈ labelOf interp s ↔ s ∈ interp p := by rfl

/-- Map an infinite trace `ρ : ℕ → S` to its ω-word of atomic-proposition labels
(`main.tex:394`). -/
def traceWord (interp : AP → Set S) (ρ : ℕ → S) : ωSequence (Set AP) :=
  ⟨fun i => labelOf interp (ρ i)⟩

@[simp] theorem traceWord_apply (interp : AP → Set S) (ρ : ℕ → S) (i : ℕ) :
    traceWord interp ρ i = labelOf interp (ρ i) := by rfl

theorem traceWord_drop (interp : AP → Set S) (ρ : ℕ → S) (k : ℕ) :
    (traceWord interp ρ).drop k = traceWord interp (fun i => ρ (i + k)) := by rfl

/-- Satisfaction of an LTL formula on an infinite state trace `ρ : ℕ → S` (`main.tex:378-386`). -/
def Sat (interp : AP → Set S) (φ : LTLFormula AP) (ρ : ℕ → S) : Prop :=
  φ.SatWord (traceWord interp ρ)

@[simp] theorem sat_atom (interp : AP → Set S) (p : AP) (ρ : ℕ → S) :
    (atom p).Sat interp ρ ↔ ρ 0 ∈ interp p := by rfl

@[simp] theorem sat_not (interp : AP → Set S) (φ : LTLFormula AP) (ρ : ℕ → S) :
    (not φ).Sat interp ρ ↔ ¬ φ.Sat interp ρ := by rfl

theorem sat_and (interp : AP → Set S) (φ ψ : LTLFormula AP) (ρ : ℕ → S) :
    (and φ ψ).Sat interp ρ ↔ φ.Sat interp ρ ∧ ψ.Sat interp ρ := by rfl

theorem sat_or (interp : AP → Set S) (φ ψ : LTLFormula AP) (ρ : ℕ → S) :
    (or φ ψ).Sat interp ρ ↔ φ.Sat interp ρ ∨ ψ.Sat interp ρ := by rfl

@[simp] theorem sat_next (interp : AP → Set S) (φ : LTLFormula AP) (ρ : ℕ → S) :
    (next φ).Sat interp ρ ↔ φ.Sat interp (fun i => ρ (i + 1)) := by rfl

theorem sat_strongUntil (interp : AP → Set S) (φ ψ : LTLFormula AP) (ρ : ℕ → S) :
    (strongUntil φ ψ).Sat interp ρ ↔
      ∃ k : ℕ, ψ.Sat interp (fun i => ρ (i + k)) ∧
        ∀ j < k, φ.Sat interp (fun i => ρ (i + j)) := by rfl

@[simp] theorem sat_tt (interp : AP → Set S) (p : AP) (ρ : ℕ → S) :
    (tt p).Sat interp ρ :=
  satWord_tt p (traceWord interp ρ)

@[simp] theorem not_sat_ff (interp : AP → Set S) (p : AP) (ρ : ℕ → S) :
    ¬ (ff p).Sat interp ρ :=
  not_satWord_ff p (traceWord interp ρ)

theorem sat_eventually (interp : AP → Set S) (p : AP) (φ : LTLFormula AP) (ρ : ℕ → S) :
    (eventually p φ).Sat interp ρ ↔ ∃ k : ℕ, φ.Sat interp (fun i => ρ (i + k)) :=
  satWord_eventually p φ (traceWord interp ρ)

theorem sat_always (interp : AP → Set S) (p : AP) (φ : LTLFormula AP) (ρ : ℕ → S) :
    (always p φ).Sat interp ρ ↔ ∀ k : ℕ, φ.Sat interp (fun i => ρ (i + k)) :=
  satWord_always p φ (traceWord interp ρ)

/-- The language `L(φ) ⊆ S^ω` of infinite state traces satisfying `φ` (`main.tex:389`). -/
def language (interp : AP → Set S) (φ : LTLFormula AP) : Set (ℕ → S) :=
  { ρ | φ.Sat interp ρ }

@[simp] theorem mem_language (interp : AP → Set S) (φ : LTLFormula AP) (ρ : ℕ → S) :
    ρ ∈ φ.language interp ↔ φ.Sat interp ρ := by rfl

end LTLFormula

/-! ### Deterministic Rabin Automata (Section 2, `main.tex:391-399`) -/

/-- A Deterministic Rabin Automaton (DRA) extends `Cslib.Automata.DA` with a collection of
Rabin acceptance pairs `(F, G) ∈ accept` (`main.tex:392`). -/
@[ext]
structure DRA (Q Symbol : Type*) extends DA Q Symbol where
  /-- The set of Rabin acceptance pairs `(F, G)`. -/
  accept : Set (Set Q × Set Q)

namespace DRA

variable {Q Symbol AP S : Type*}

/-- A DRA accepts an infinite word `w` iff there exists a Rabin pair `(F, G) ∈ accept` such that
the unique run visits `F` infinitely often and `G` only finitely often (`main.tex:392`). -/
instance : ωAcceptor (DRA Q Symbol) Symbol where
  Accepts A w :=
    ∃ FG ∈ A.accept,
      (∃ᶠ k in atTop, A.run w k ∈ FG.1) ∧ (∀ᶠ k in atTop, A.run w k ∉ FG.2)

theorem accepts_iff (A : DRA Q Symbol) (w : ωSequence Symbol) :
    ωAcceptor.Accepts A w ↔
      ∃ FG ∈ A.accept,
        (∃ᶠ k in atTop, A.run w k ∈ FG.1) ∧ (∀ᶠ k in atTop, A.run w k ∉ FG.2) :=
  Iff.rfl

/-- For a finite-state DRA, acceptance is characterized by `Cslib.ωSequence.infOcc`: some Rabin
pair `(F, G)` has `infOcc (A.run w)` meeting `F` and disjoint from `G`. -/
theorem accepts_iff_infOcc [Finite Q] (A : DRA Q Symbol) (w : ωSequence Symbol) :
    ωAcceptor.Accepts A w ↔
      ∃ FG ∈ A.accept,
        ((A.run w).infOcc ∩ FG.1).Nonempty ∧ Disjoint (A.run w).infOcc FG.2 := by
  constructor
  · rintro ⟨⟨F, G⟩, hFG, hF, hG⟩
    refine ⟨(F, G), hFG, ?_, ?_⟩
    · obtain ⟨q, hqF, hqinf⟩ := frequently_in_finite_type.mp hF
      exact ⟨q, hqinf, hqF⟩
    · rw [Set.disjoint_left]
      intro q hqinf hqG
      have hfreq : ∃ᶠ k in atTop, A.run w k ∈ G :=
        hqinf.mono fun k hk => hk ▸ hqG
      exact hfreq hG
  · rintro ⟨⟨F, G⟩, hFG, ⟨q, hqinf, hqF⟩, hdisj⟩
    refine ⟨(F, G), hFG, hqinf.mono fun k hk => hk ▸ hqF, ?_⟩
    by_contra hnot
    have hfreq : ∃ᶠ k in atTop, A.run w k ∈ G := by
      simpa only [Filter.not_eventually, not_not] using hnot
    obtain ⟨g, hgG, hginf⟩ := frequently_in_finite_type.mp hfreq
    exact Set.disjoint_left.mp hdisj hginf hgG

/-- Replace the initial state of a DRA by `q` (`main.tex:756`). -/
@[expose] def withStart (A : DRA Q Symbol) (q : Q) : DRA Q Symbol :=
  { A with start := q }

@[simp] theorem withStart_tr (A : DRA Q Symbol) (q : Q) : (A.withStart q).tr = A.tr := rfl
@[simp] theorem withStart_start (A : DRA Q Symbol) (q : Q) : (A.withStart q).start = q := rfl
@[simp] theorem withStart_accept (A : DRA Q Symbol) (q : Q) :
    (A.withStart q).accept = A.accept := rfl

/-- Shifting a DRA run by `k` steps equals the run starting from `A.run w k` on `w.drop k`. -/
theorem run_drop (A : DRA Q Symbol) (w : ωSequence Symbol) (k : ℕ) :
    (A.run w).drop k = (A.withStart (A.run w k)).run (w.drop k) := by
  ext n
  induction n with
  | zero =>
    change A.run w (0 + k) = A.run w k
    rw [Nat.zero_add]
  | succ n ih =>
    change A.run w (n + 1 + k) = A.tr ((A.withStart (A.run w k)).run (w.drop k) n) (w (n + k))
    have hidx : n + 1 + k = (n + k) + 1 := by omega
    rw [hidx, DA.run_succ, ← ih]
    rfl

/-- Suffix invariance: `A` accepts `w` iff `A.withStart (A.run w k)` accepts `w.drop k`. -/
theorem accepts_drop_iff (A : DRA Q Symbol) (w : ωSequence Symbol) (k : ℕ) :
    ωAcceptor.Accepts A w ↔ ωAcceptor.Accepts (A.withStart (A.run w k)) (w.drop k) := by
  have hfreq : ∀ s : Set Q,
      (∃ᶠ n in atTop, A.run w n ∈ s) ↔
        (∃ᶠ n in atTop, (A.withStart (A.run w k)).run (w.drop k) n ∈ s) := by
    intro s
    rw [← run_drop]
    constructor
    · intro h
      rw [Filter.frequently_atTop] at h ⊢
      intro N
      obtain ⟨m, hm, hms⟩ := h (N + k)
      refine ⟨m - k, by omega, ?_⟩
      change A.run w (m - k + k) ∈ s
      rwa [Nat.sub_add_cancel (by omega)]
    · intro h
      rw [Filter.frequently_atTop] at h ⊢
      intro N
      obtain ⟨m, hm, hms⟩ := h N
      exact ⟨m + k, by omega, hms⟩
  have hev : ∀ s : Set Q,
      (∀ᶠ n in atTop, A.run w n ∉ s) ↔
        (∀ᶠ n in atTop, (A.withStart (A.run w k)).run (w.drop k) n ∉ s) := by
    intro s
    simpa only [← Filter.not_frequently, not_not] using not_congr (hfreq s)
  simp only [accepts_iff, withStart_accept]
  exact exists_congr fun FG => and_congr_right fun _ => and_congr (hfreq FG.1) (hev FG.2)

/-- Acceptance of an infinite state trace `ρ : ℕ → S` by a DRA over `2^AP` (`main.tex:394`). -/
def AcceptsTrace (A : DRA Q (Set AP)) (interp : AP → Set S) (ρ : ℕ → S) : Prop :=
  ωAcceptor.Accepts A (LTLFormula.traceWord interp ρ)

/-- Characterization of `DRA.AcceptsTrace`. -/
theorem acceptsTrace_iff (A : DRA Q (Set AP)) (interp : AP → Set S) (ρ : ℕ → S) :
    A.AcceptsTrace interp ρ ↔ ωAcceptor.Accepts A (LTLFormula.traceWord interp ρ) := Iff.rfl

/-- The language `L(A) ⊆ S^ω` of infinite state traces accepted by `A` (`main.tex:394`). -/
def traceLanguage (A : DRA Q (Set AP)) (interp : AP → Set S) : Set (ℕ → S) :=
  { ρ | A.AcceptsTrace interp ρ }

@[simp] theorem mem_traceLanguage (A : DRA Q (Set AP)) (interp : AP → Set S) (ρ : ℕ → S) :
    ρ ∈ A.traceLanguage interp ↔ A.AcceptsTrace interp ρ := by rfl

/-- If `A` recognizes `φ.wordLanguage` over `2^AP`, then
`A.traceLanguage interp = φ.language interp` for every state universe `S` and proposition
interpretation `interp : AP → Set S`. -/
theorem traceLanguage_eq_of_language_eq {A : DRA Q (Set AP)} {φ : LTLFormula AP}
    (h : ωAcceptor.language A = φ.wordLanguage) (interp : AP → Set S) :
    A.traceLanguage interp = φ.language interp := by
  ext ρ
  have hmem : LTLFormula.traceWord interp ρ ∈ ωAcceptor.language A ↔
      LTLFormula.traceWord interp ρ ∈ φ.wordLanguage := by
    rw [h]
  exact hmem

/-- A state `q` of `A` is *empty* if `L(q) = ∅` (`main.tex:756`). -/
def IsEmptyState (A : DRA Q (Set AP)) (interp : AP → Set S) (q : Q) : Prop :=
  (A.withStart q).traceLanguage interp = ∅

/-- A state `q` of `A` is *universal* if `L(q) = S^ω` (`main.tex:756`). -/
def IsUniversalState (A : DRA Q (Set AP)) (interp : AP → Set S) (q : Q) : Prop :=
  (A.withStart q).traceLanguage interp = Set.univ

/-- If a state `q` is empty, no trace starting from `q` is accepted. -/
theorem not_acceptsTrace_of_isEmptyState {A : DRA Q (Set AP)} {interp : AP → Set S} {q : Q}
    (hq : A.IsEmptyState interp q) (ρ : ℕ → S) :
    ¬ (A.withStart q).AcceptsTrace interp ρ := by
  intro hacc
  have : ρ ∈ (A.withStart q).traceLanguage interp := hacc
  rw [hq] at this
  exact this

/-- If a state `q` is universal, every trace starting from `q` is accepted. -/
theorem acceptsTrace_of_isUniversalState {A : DRA Q (Set AP)} {interp : AP → Set S} {q : Q}
    (hq : A.IsUniversalState interp q) (ρ : ℕ → S) :
    (A.withStart q).AcceptsTrace interp ρ := by
  have : ρ ∈ (A.withStart q).traceLanguage interp := by
    rw [hq]
    trivial
  exact this

end DRA

end Papers.arxiv_2508_07963
