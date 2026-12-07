module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Ginesin, Max von Hippel, Cristina
   Nita-Rotaru, "Automated Channel Fault Analysis with Tofu", arXiv:2605.01721,
   https://arxiv.org/abs/2605.01721. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01721.AttackSynthesis
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Zip
import Mathlib.Logic.Relation

/-!
# Prefix-Token LTL Encodings and Product Breakpoint Automaton

This module provides explicit binary bit-string encodings for finite-state processes and LTL
formulas over `ℕ`, together with a single-pass prefix-token Vardi–Wolper breakpoint transition
checker `checkProdStep` on product configurations `ProdCfg`, its fold-correctness theorems
(`foldl_initScanStep`, `foldl_scanStep`), and linear configuration bit-length bounds
(`length_encProdCfg_le_of_reachable`).

## Main definitions

* `Papers.arxiv_2605_01721.LTLKind`, `Papers.arxiv_2605_01721.LTLFormula.tokens`,
  `Papers.arxiv_2605_01721.encLTL`: prefix-token encoding of `LTLFormula ℕ`.
* `Papers.arxiv_2605_01721.FinProcess`, `Papers.arxiv_2605_01721.encFinProcess`,
  `Papers.arxiv_2605_01721.MCInstance`, `Papers.arxiv_2605_01721.encMCInstance`: explicit
  finite-state process encoding and LTL model-checking instances.
* `Papers.arxiv_2605_01721.LTLModelCheckViolation`,
  `Papers.arxiv_2605_01721.LTLModelCheckValid`: LTL model-checking decision problems.
* `Papers.arxiv_2605_01721.ProdCfg`, `Papers.arxiv_2605_01721.encProdCfg`,
  `Papers.arxiv_2605_01721.checkProdStep`, `Papers.arxiv_2605_01721.isAcceptCfg`:
  single-pass breakpoint transition relation on product configurations.

## Main results

* `Papers.arxiv_2605_01721.LTLFormula.tokens_injective`: injectivity of prefix-token encoding.
* `Papers.arxiv_2605_01721.foldl_initScanStep`, `Papers.arxiv_2605_01721.foldl_scanStep`:
  correctness of the bottom-up reverse-token scans.
* `Papers.arxiv_2605_01721.length_encProdCfg_le_of_reachable`: linear bit-length bound for
  reachable product configurations.
-/

public section

namespace Papers.arxiv_2605_01721

open Cslib Turing.MultiTapeTM

/-! ### Prefix-Token Encoding of `LTLFormula ℕ` -/

/-- Token tags for prefix serialization of LTL formulas (`def:ltl-syntax`). -/
inductive LTLKind where
  /-- Constant `⊤`. -/
  | top
  /-- Atomic proposition `p`. -/
  | atom
  /-- Negation `¬`. -/
  | neg
  /-- Conjunction `∧`. -/
  | and
  /-- Next-time `X`. -/
  | next
  /-- Strong until `U`. -/
  | untilTok
  deriving DecidableEq, Repr

instance : Finite LTLKind :=
  Finite.of_surjective
    (fun i : Fin 6 =>
      [LTLKind.top, .atom, .neg, .and, .next, .untilTok][i])
    fun k => by
      cases k
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]

/-- Canonical index of an `LTLKind` tag in `0..5`. -/
@[expose] def LTLKind.index : LTLKind → ℕ
  | .top => 0
  | .atom => 1
  | .neg => 2
  | .and => 3
  | .next => 4
  | .untilTok => 5

theorem LTLKind.index_injective : Function.Injective LTLKind.index := by
  intro a b h
  cases a <;> cases b <;> simp_all [LTLKind.index]

/-- Unary encoding of `LTLKind` tags. -/
def encLTLKind : LTLKind ↪ List Bool :=
  ⟨fun k => encUnary k.index, encUnary.injective.comp LTLKind.index_injective⟩

/-- Framed pair encoding of an LTL prefix token `(kind, propId)`. -/
abbrev encLTLToken : LTLKind × ℕ ↪ List Bool := encPair encLTLKind encNat

/-- Prefix-order tokenization of an LTL formula over `ℕ`. -/
@[expose] def LTLFormula.tokens : LTLFormula ℕ → List (LTLKind × ℕ)
  | .top => [(.top, 0)]
  | .atom p => [(.atom, p)]
  | .neg φ => (.neg, 0) :: φ.tokens
  | .and φ ψ => (.and, 0) :: (φ.tokens ++ ψ.tokens)
  | .next φ => (.next, 0) :: φ.tokens
  | .until φ ψ => (.untilTok, 0) :: (φ.tokens ++ ψ.tokens)

theorem LTLFormula.tokens_ne_nil (φ : LTLFormula ℕ) : φ.tokens ≠ [] := by
  cases φ <;> simp [tokens]

@[simp]
theorem LTLFormula.length_tokens_top : (LTLFormula.top : LTLFormula ℕ).tokens.length = 1 :=
  rfl

@[simp]
theorem LTLFormula.length_tokens_atom (p : ℕ) : (LTLFormula.atom p).tokens.length = 1 :=
  rfl

@[simp]
theorem LTLFormula.length_tokens_neg (φ : LTLFormula ℕ) :
    (LTLFormula.neg φ).tokens.length = φ.tokens.length + 1 :=
  rfl

@[simp]
theorem LTLFormula.length_tokens_and (φ ψ : LTLFormula ℕ) :
    (LTLFormula.and φ ψ).tokens.length = φ.tokens.length + ψ.tokens.length + 1 := by
  simp [tokens]

@[simp]
theorem LTLFormula.length_tokens_next (φ : LTLFormula ℕ) :
    (LTLFormula.next φ).tokens.length = φ.tokens.length + 1 :=
  rfl

@[simp]
theorem LTLFormula.length_tokens_until (φ ψ : LTLFormula ℕ) :
    (LTLFormula.until φ ψ).tokens.length = φ.tokens.length + ψ.tokens.length + 1 := by
  simp [tokens]

/-- Prefix tokenization is uniquely decodable from any concatenated suffix. -/
theorem LTLFormula.tokens_append_inj {φ ψ : LTLFormula ℕ} {r r' : List (LTLKind × ℕ)}
    (h : φ.tokens ++ r = ψ.tokens ++ r') : φ = ψ ∧ r = r' := by
  induction φ generalizing ψ r r' with
  | top =>
    cases ψ <;> simp_all [tokens]
  | atom p =>
    cases ψ <;> simp_all [tokens]
  | neg φ ih =>
    cases ψ <;> simp only [tokens, List.cons_append, List.cons.injEq] at h
    · cases h.1
    · cases h.1
    · obtain ⟨rfl, hr⟩ := ih h.2
      exact ⟨rfl, hr⟩
    · cases h.1
    · cases h.1
    · cases h.1
  | and φ₁ φ₂ ih₁ ih₂ =>
    cases ψ <;> simp only [tokens, List.cons_append, List.append_assoc, List.cons.injEq] at h
    · cases h.1
    · cases h.1
    · cases h.1
    · obtain ⟨rfl, h2⟩ := ih₁ h.2
      obtain ⟨rfl, hr⟩ := ih₂ h2
      exact ⟨rfl, hr⟩
    · cases h.1
    · cases h.1
  | next φ ih =>
    cases ψ <;> simp only [tokens, List.cons_append, List.cons.injEq] at h
    · cases h.1
    · cases h.1
    · cases h.1
    · cases h.1
    · obtain ⟨rfl, hr⟩ := ih h.2
      exact ⟨rfl, hr⟩
    · cases h.1
  | «until» φ₁ φ₂ ih₁ ih₂ =>
    cases ψ <;> simp only [tokens, List.cons_append, List.append_assoc, List.cons.injEq] at h
    · cases h.1
    · cases h.1
    · cases h.1
    · cases h.1
    · cases h.1
    · obtain ⟨rfl, h2⟩ := ih₁ h.2
      obtain ⟨rfl, hr⟩ := ih₂ h2
      exact ⟨rfl, hr⟩

/-- Prefix tokenization of `LTLFormula ℕ` is injective. -/
theorem LTLFormula.tokens_injective : Function.Injective LTLFormula.tokens := fun _ _ h =>
  (LTLFormula.tokens_append_inj (r := []) (r' := []) (by simpa using h)).1

/-- Bit-string encoding of `LTLFormula ℕ` as its framed prefix token list. -/
def encLTL : LTLFormula ℕ ↪ List Bool :=
  ⟨fun φ => encList encLTLToken φ.tokens,
    fun _ _ h => LTLFormula.tokens_injective ((encList encLTLToken).injective h)⟩

theorem encLTL_apply (φ : LTLFormula ℕ) : encLTL φ = encList encLTLToken φ.tokens := by
  rfl

theorem length_tokens_le_encLTL (φ : LTLFormula ℕ) : φ.tokens.length ≤ (encLTL φ).length := by
  rw [encLTL_apply]
  exact length_le_length_encList encLTLToken φ.tokens

/-! ### Explicit Finite-State Process Encoding (`def:process`) -/

/-- Explicit finite-state process representation with states `Fin labels.length`, atomic
propositions in `ℕ`, and action labels in `ℕ` (`def:process`). -/
@[ext]
structure FinProcess where
  /-- Initial state index `s₀`. -/
  init : ℕ
  /-- Input action list `I`. -/
  inputs : List ℕ
  /-- Output action list `O`. -/
  outputs : List ℕ
  /-- State labeling table: `labels[s]` lists the atomic propositions true at state `s`. -/
  labels : List (List ℕ)
  /-- Explicit transition list `(s, α, s')` where `α = none` denotes `τ`. -/
  transitions : List (ℕ × Option ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Standard binary bit-string encoding of `FinProcess`. -/
enc_structure encFinProcess : FinProcess where
  init : encNat,
  inputs : (encList encNat),
  outputs : (encList encNat),
  labels : (encList (encList encNat)),
  transitions : (encList (encPair encNat (encPair (encOption encNat) encNat)))

/-- Well-formedness of an explicit `FinProcess`: `init` is in range, `I` and `O` are disjoint,
and every transition has in-range endpoints and visible action in `I ∪ O`. -/
@[expose] def FinProcess.WellFormed (P : FinProcess) : Prop :=
  P.init < P.labels.length ∧
    (∀ a ∈ P.inputs, a ∉ P.outputs) ∧
    (∀ t ∈ P.transitions,
      t.1 < P.labels.length ∧ t.2.2 < P.labels.length ∧
        ∀ a, t.2.1 = some a → a ∈ P.inputs ∨ a ∈ P.outputs)

/-- Computable Boolean checker for `FinProcess.WellFormed`. -/
@[expose] def FinProcess.checkWellFormed (P : FinProcess) : Bool :=
  decide (P.init < P.labels.length) &&
    (P.inputs.all fun a => !P.outputs.contains a) &&
    (P.transitions.all fun t =>
      decide (t.1 < P.labels.length) &&
        decide (t.2.2 < P.labels.length) &&
        t.2.1.elim true (fun a => P.inputs.contains a || P.outputs.contains a))

theorem FinProcess.checkWellFormed_eq_true_iff (P : FinProcess) :
    P.checkWellFormed = true ↔ P.WellFormed := by
  simp only [checkWellFormed, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · rintro ⟨⟨hi, hio⟩, htr⟩
    refine ⟨hi, fun a ha hmem => hio a ha (List.contains_iff_mem.mpr hmem), fun t ht => ?_⟩
    obtain ⟨⟨h1, h2⟩, ha⟩ := htr t ht
    refine ⟨h1, h2, fun a hsome => ?_⟩
    rw [hsome] at ha
    simpa [Bool.or_eq_true, List.contains_iff_mem] using ha
  · rintro ⟨hi, hio, htr⟩
    refine ⟨⟨hi, fun a ha hmem => hio a ha (List.contains_iff_mem.mp hmem)⟩, fun t ht => ?_⟩
    obtain ⟨h1, h2, ha⟩ := htr t ht
    refine ⟨⟨h1, h2⟩, ?_⟩
    cases hopt : t.2.1 with
    | none => rfl
    | some a => simpa [Bool.or_eq_true, List.contains_iff_mem] using ha a hopt

/-- Interpret a well-formed `FinProcess` as a semantic `Process ℕ ℕ (Fin P.labels.length)`. -/
def FinProcess.toProcess (P : FinProcess) (h : P.WellFormed) :
    Process ℕ ℕ (Fin P.labels.length) where
  Tr s α s' := (s.val, α, s'.val) ∈ P.transitions
  ap := { p | ∃ L ∈ P.labels, p ∈ L }
  ap_finite := by
    refine (P.labels.flatten.toFinset.finite_toSet).subset fun p hp => ?_
    rcases hp with ⟨L, hL, hpL⟩
    exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨L, hL, hpL⟩)
  inputs := { a | a ∈ P.inputs }
  inputs_finite := P.inputs.finite_toSet
  outputs := { a | a ∈ P.outputs }
  outputs_finite := P.outputs.finite_toSet
  disjoint_io := by
    rw [Set.disjoint_left]
    exact h.2.1
  init := ⟨P.init, h.1⟩
  tr_valid s a s' htr := by
    obtain ⟨_, _, htr_wf⟩ := h
    exact (htr_wf _ htr).2.2 a rfl
  label s := { p | p ∈ P.labels[s] }
  label_subset s p hp := ⟨P.labels[s], List.getElem_mem s.isLt, hp⟩

theorem FinProcess.toProcess_tr_iff (P : FinProcess) (h : P.WellFormed)
    (s s' : Fin P.labels.length) (α : Option ℕ) :
    (P.toProcess h).Tr s α s' ↔ (s.val, α, s'.val) ∈ P.transitions := by rfl

theorem FinProcess.toProcess_init (P : FinProcess) (h : P.WellFormed) :
    (P.toProcess h).init = ⟨P.init, h.1⟩ := by rfl

theorem FinProcess.toProcess_label (P : FinProcess) (h : P.WellFormed)
    (s : Fin P.labels.length) :
    (P.toProcess h).label s = { p | p ∈ P.labels[s] } := by rfl

theorem FinProcess.toProcess_inputs (P : FinProcess) (h : P.WellFormed) :
    (P.toProcess h).inputs = { a | a ∈ P.inputs } := by rfl

theorem FinProcess.toProcess_outputs (P : FinProcess) (h : P.WellFormed) :
    (P.toProcess h).outputs = { a | a ∈ P.outputs } := by rfl

theorem FinProcess.toProcess_ap (P : FinProcess) (h : P.WellFormed) :
    (P.toProcess h).ap = { p | ∃ L ∈ P.labels, p ∈ L } := by rfl

/-- An explicit LTL model-checking instance `(P, φ)`. -/
abbrev MCInstance : Type := FinProcess × LTLFormula ℕ

/-- Bit-string encoding of an LTL model-checking instance `(P, φ)`. -/
abbrev encMCInstance : MCInstance ↪ List Bool := encPair encFinProcess encLTL

/-- The LTL model-checking violation problem `{ (P, φ) | P well-formed ∧ P ⊭ φ }`. -/
@[expose] def LTLModelCheckViolation : Set MCInstance :=
  { I | ∃ h : I.1.WellFormed, ¬ (I.1.toProcess h).Models I.2 }

theorem mem_ltlModelCheckViolation_iff (I : MCInstance) :
    I ∈ LTLModelCheckViolation ↔ ∃ h : I.1.WellFormed, ¬ (I.1.toProcess h).Models I.2 :=
  Iff.rfl

/-- The LTL model-checking validity problem `{ (P, φ) | P well-formed ∧ P ⊨ φ }`. -/
@[expose] def LTLModelCheckValid : Set MCInstance :=
  { I | ∃ h : I.1.WellFormed, (I.1.toProcess h).Models I.2 }

theorem mem_ltlModelCheckValid_iff (I : MCInstance) :
    I ∈ LTLModelCheckValid ↔ I.1.WellFormed ∧ I ∉ LTLModelCheckViolation := by
  simp only [LTLModelCheckValid, LTLModelCheckViolation, Set.mem_ofPred_eq, not_exists, not_not]
  exact ⟨fun ⟨h, hm⟩ => ⟨h, fun _ => hm⟩, fun ⟨h, hm⟩ => ⟨h, hm h⟩⟩

/-! ### Product Breakpoint Configuration and Single-Pass Token Scanner -/

/-- Configuration of the synchronous product of `P` and the prefix-token breakpoint Büchi
automaton for `¬φ`. `stateIdx` is encoded in unary (since `stateIdx < P.labels.length`). -/
@[ext]
structure ProdCfg where
  /-- `true` only for the unique pre-initial state `initCfg`. -/
  isInit : Bool
  /-- Current state index of `P`. -/
  stateIdx : ℕ
  /-- Guessed truth values for `X`-tokens (in `φ.tokens.reverse` indexing). -/
  xBits : List Bool
  /-- Guessed truth values for `U`-tokens (in `φ.tokens.reverse` indexing). -/
  uBits : List Bool
  /-- Active Miyano–Hayashi breakpoint debts for `U`-tokens (in `φ.tokens.reverse` indexing). -/
  dBits : List Bool
  deriving DecidableEq, Repr

/-- Bit-string encoding of `ProdCfg` with `stateIdx` in unary and bit vectors as raw bits. -/
enc_structure encProdCfg : ProdCfg where
  isInit : encBool,
  stateIdx : encUnary,
  xBits : encBits,
  uBits : encBits,
  dBits : encBits

/-- Unique canonical pre-initial configuration of the product automaton. -/
@[expose] def initCfg : ProdCfg := ⟨true, 0, [], [], []⟩

/-- Accepting condition for `ProdCfg`: non-initial, valid dimensions, and empty breakpoint debt
set (`dBits` all `false`). -/
@[expose] def isAcceptCfg (I : MCInstance) (c : ProdCfg) : Bool :=
  !c.isInit &&
    decide (c.stateIdx < I.1.labels.length) &&
    decide (c.xBits.length = I.2.tokens.length) &&
    decide (c.uBits.length = I.2.tokens.length) &&
    decide (c.dBits.length = I.2.tokens.length) &&
    c.dBits.all fun b => !b

theorem isAcceptCfg_eq_true_iff (I : MCInstance) (c : ProdCfg) :
    isAcceptCfg I c = true ↔
      c.isInit = false ∧
        c.stateIdx < I.1.labels.length ∧
        c.xBits.length = I.2.tokens.length ∧
        c.uBits.length = I.2.tokens.length ∧
        c.dBits.length = I.2.tokens.length ∧
        (c.dBits.all fun b => !b) = true := by
  have hdef : isAcceptCfg I c =
      (!c.isInit && decide (c.stateIdx < I.1.labels.length) &&
        decide (c.xBits.length = I.2.tokens.length) &&
        decide (c.uBits.length = I.2.tokens.length) &&
        decide (c.dBits.length = I.2.tokens.length) &&
        c.dBits.all fun b => !b) := rfl
  rw [hdef]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, and_assoc]

/-- Single-token update for the initial configuration check (evaluating `φ` at `(L, x, u)` while
enforcing canonical `false` bits at non-matching token positions). -/
@[expose] def initScanStepAt (L : List ℕ) (x u : List Bool)
    (k : LTLKind) (p r : ℕ) (acc : List Bool × Bool) : List Bool × Bool :=
  let st := acc.1
  let ok := acc.2
  match k with
  | .top =>
    (true :: st, ok && !x.getD r false && !u.getD r false)
  | .atom =>
    (L.contains p :: st, ok && !x.getD r false && !u.getD r false)
  | .neg =>
    ((!st.headD false) :: st.tail, ok && !x.getD r false && !u.getD r false)
  | .and =>
    ((st.headD false && st.tail.headD false) :: st.tail.tail,
      ok && !x.getD r false && !u.getD r false)
  | .next =>
    (x.getD r false :: st.tail, ok && !u.getD r false)
  | .untilTok =>
    (u.getD r false :: st.tail.tail, ok && !x.getD r false)

/-- Fold step wrapper for `initScanStepAt`. -/
@[expose] def initScanStep (L : List ℕ) (x u : List Bool)
    (acc : List Bool × Bool) (item : (LTLKind × ℕ) × ℕ) : List Bool × Bool :=
  initScanStepAt L x u item.1.1 item.1.2 item.2 acc

/-- Each `initScanStep` grows the evaluation stack by at most one Boolean entry. -/
theorem length_initScanStep_fst_le (L : List ℕ) (x u : List Bool) (acc : List Bool × Bool)
    (item : (LTLKind × ℕ) × ℕ) :
    (initScanStep L x u acc item).1.length ≤ acc.1.length + 1 := by
  rcases acc with ⟨st, ok⟩
  rcases item with ⟨⟨k, p⟩, r⟩
  cases k <;> rcases st with _ | ⟨a, _ | ⟨b, st⟩⟩ <;> simp [initScanStep, initScanStepAt]

/-- Single-token update for the two-state breakpoint transition check between `(L, x, u, d)` and
`(L', x', u', d')`. Evaluates both subformula stacks simultaneously and enforces all `X`-step,
`U`-unfolding, breakpoint debt-update, and canonical-zero invariants. -/
@[expose] def scanStepAt (L L' : List ℕ) (x u d x' u' d' : List Bool) (dEmpty : Bool)
    (k : LTLKind) (p r : ℕ) (acc : List Bool × List Bool × Bool) :
    List Bool × List Bool × Bool :=
  let st₁ := acc.1
  let st₂ := acc.2.1
  let ok := acc.2.2
  match k with
  | .top =>
    (true :: st₁, true :: st₂,
      ok && !x.getD r false && !u.getD r false && !d.getD r false &&
        !x'.getD r false && !u'.getD r false && !d'.getD r false)
  | .atom =>
    (L.contains p :: st₁, L'.contains p :: st₂,
      ok && !x.getD r false && !u.getD r false && !d.getD r false &&
        !x'.getD r false && !u'.getD r false && !d'.getD r false)
  | .neg =>
    ((!st₁.headD false) :: st₁.tail, (!st₂.headD false) :: st₂.tail,
      ok && !x.getD r false && !u.getD r false && !d.getD r false &&
        !x'.getD r false && !u'.getD r false && !d'.getD r false)
  | .and =>
    ((st₁.headD false && st₁.tail.headD false) :: st₁.tail.tail,
      (st₂.headD false && st₂.tail.headD false) :: st₂.tail.tail,
      ok && !x.getD r false && !u.getD r false && !d.getD r false &&
        !x'.getD r false && !u'.getD r false && !d'.getD r false)
  | .next =>
    let a₂ := st₂.headD false
    (x.getD r false :: st₁.tail, x'.getD r false :: st₂.tail,
      ok && (x.getD r false == a₂) &&
        !u.getD r false && !d.getD r false && !u'.getD r false && !d'.getD r false)
  | .untilTok =>
    let a₁ := st₁.headD false
    let b₁ := st₁.tail.headD false
    let ur := u.getD r false
    let ur' := u'.getD r false
    let dr := d.getD r false
    let dr' := d'.getD r false
    let unfoldOk := ur == (b₁ || (a₁ && ur'))
    let debtOk := dr' == if dEmpty then ur' else (dr && !b₁)
    (ur :: st₁.tail.tail, ur' :: st₂.tail.tail,
      ok && !x.getD r false && !x'.getD r false && unfoldOk && debtOk)

/-- Fold step wrapper for `scanStepAt`. -/
@[expose] def scanStep (L L' : List ℕ) (x u d x' u' d' : List Bool) (dEmpty : Bool)
    (acc : List Bool × List Bool × Bool) (item : (LTLKind × ℕ) × ℕ) :
    List Bool × List Bool × Bool :=
  scanStepAt L L' x u d x' u' d' dEmpty item.1.1 item.1.2 item.2 acc

/-- Each `scanStep` grows the first evaluation stack by at most one Boolean entry. -/
theorem length_scanStep_fst_le (L L' : List ℕ) (x u d x' u' d' : List Bool) (dEmpty : Bool)
    (acc : List Bool × List Bool × Bool) (item : (LTLKind × ℕ) × ℕ) :
    (scanStep L L' x u d x' u' d' dEmpty acc item).1.length ≤ acc.1.length + 1 := by
  rcases acc with ⟨st₁, st₂, ok⟩
  rcases item with ⟨⟨k, p⟩, r⟩
  cases k <;> rcases st₁ with _ | ⟨a, _ | ⟨b, st₁⟩⟩ <;> simp [scanStep, scanStepAt]

/-- Each `scanStep` grows the second evaluation stack by at most one Boolean entry. -/
theorem length_scanStep_snd_fst_le (L L' : List ℕ) (x u d x' u' d' : List Bool) (dEmpty : Bool)
    (acc : List Bool × List Bool × Bool) (item : (LTLKind × ℕ) × ℕ) :
    (scanStep L L' x u d x' u' d' dEmpty acc item).2.1.length ≤ acc.2.1.length + 1 := by
  rcases acc with ⟨st₁, st₂, ok⟩
  rcases item with ⟨⟨k, p⟩, r⟩
  cases k <;> rcases st₂ with _ | ⟨a, _ | ⟨b, st₂⟩⟩ <;> simp [scanStep, scanStepAt]

/-- Full one-step transition checker on `ProdCfg` for the product of `I.1` and the breakpoint
automaton for `¬I.2`. -/
@[expose] def checkProdStep (I : MCInstance) (c c' : ProdCfg) : Bool :=
  let P := I.1
  let φ := I.2
  let N := φ.tokens.length
  if c.isInit then
    decide (c = initCfg) &&
      !c'.isInit &&
      decide (c'.stateIdx = P.init) &&
      decide (P.init < P.labels.length) &&
      decide (c'.xBits.length = N) &&
      decide (c'.uBits.length = N) &&
      decide (c'.dBits.length = N) &&
      (c'.dBits.all fun b => !b) &&
      let res :=
        (φ.tokens.reverse.zipIdx).foldl
          (initScanStep (P.labels.getD c'.stateIdx []) c'.xBits c'.uBits)
          ([], true)
      res.2 && !(res.1.headD false)
  else
    !c'.isInit &&
      decide (c.stateIdx < P.labels.length) &&
      decide (c'.stateIdx < P.labels.length) &&
      (P.transitions.any fun t =>
        decide (t.1 = c.stateIdx) && decide (t.2.2 = c'.stateIdx)) &&
      decide (c.xBits.length = N) &&
      decide (c.uBits.length = N) &&
      decide (c.dBits.length = N) &&
      decide (c'.xBits.length = N) &&
      decide (c'.uBits.length = N) &&
      decide (c'.dBits.length = N) &&
      let dEmpty := c.dBits.all fun b => !b
      let res :=
        (φ.tokens.reverse.zipIdx).foldl
          (scanStep
            (P.labels.getD c.stateIdx []) (P.labels.getD c'.stateIdx [])
            c.xBits c.uBits c.dBits c'.xBits c'.uBits c'.dBits dEmpty)
          ([], [], true)
      res.2.2

/-! ### Recursive Evaluation Specification and Fold Correctness -/

/-- Recursive Boolean evaluation of subformula `θ` (located at reverse-token offset `off`)
using atomic labels `L` and guessed temporal truth vectors `x, u`. -/
@[expose] def tokEval (L : List ℕ) (x u : List Bool) : LTLFormula ℕ → ℕ → Bool
  | .top, _ => true
  | .atom p, _ => L.contains p
  | .neg θ₁, off => !tokEval L x u θ₁ off
  | .and θ₁ θ₂, off =>
    tokEval L x u θ₁ (off + θ₂.tokens.length) && tokEval L x u θ₂ off
  | .next θ₁, off => x.getD (off + θ₁.tokens.length) false
  | .until θ₁ θ₂, off => u.getD (off + θ₂.tokens.length + θ₁.tokens.length) false

/-- Recursive canonical-zero check on `x, u` over subformula `θ` at reverse-token offset `off`. -/
@[expose] def tokCanonOk (x u : List Bool) : LTLFormula ℕ → ℕ → Bool
  | .top, off => !x.getD off false && !u.getD off false
  | .atom _, off => !x.getD off false && !u.getD off false
  | .neg θ₁, off =>
    tokCanonOk x u θ₁ off &&
      !x.getD (off + θ₁.tokens.length) false && !u.getD (off + θ₁.tokens.length) false
  | .and θ₁ θ₂, off =>
    tokCanonOk x u θ₂ off &&
      tokCanonOk x u θ₁ (off + θ₂.tokens.length) &&
      !x.getD (off + θ₂.tokens.length + θ₁.tokens.length) false &&
      !u.getD (off + θ₂.tokens.length + θ₁.tokens.length) false
  | .next θ₁, off =>
    tokCanonOk x u θ₁ off && !u.getD (off + θ₁.tokens.length) false
  | .until θ₁ θ₂, off =>
    tokCanonOk x u θ₂ off &&
      tokCanonOk x u θ₁ (off + θ₂.tokens.length) &&
      !x.getD (off + θ₂.tokens.length + θ₁.tokens.length) false

/-- Recursive two-state breakpoint consistency check over subformula `θ` at offset `off`. -/
@[expose] def tokStepOk (L L' : List ℕ) (x u d x' u' d' : List Bool) (dEmpty : Bool) :
    LTLFormula ℕ → ℕ → Bool
  | .top, off =>
    !x.getD off false && !u.getD off false && !d.getD off false &&
      !x'.getD off false && !u'.getD off false && !d'.getD off false
  | .atom _, off =>
    !x.getD off false && !u.getD off false && !d.getD off false &&
      !x'.getD off false && !u'.getD off false && !d'.getD off false
  | .neg θ₁, off =>
    let r := off + θ₁.tokens.length
    tokStepOk L L' x u d x' u' d' dEmpty θ₁ off &&
      !x.getD r false && !u.getD r false && !d.getD r false &&
      !x'.getD r false && !u'.getD r false && !d'.getD r false
  | .and θ₁ θ₂, off =>
    let r := off + θ₂.tokens.length + θ₁.tokens.length
    tokStepOk L L' x u d x' u' d' dEmpty θ₂ off &&
      tokStepOk L L' x u d x' u' d' dEmpty θ₁ (off + θ₂.tokens.length) &&
      !x.getD r false && !u.getD r false && !d.getD r false &&
      !x'.getD r false && !u'.getD r false && !d'.getD r false
  | .next θ₁, off =>
    let r := off + θ₁.tokens.length
    tokStepOk L L' x u d x' u' d' dEmpty θ₁ off &&
      (x.getD r false == tokEval L' x' u' θ₁ off) &&
      !u.getD r false && !d.getD r false && !u'.getD r false && !d'.getD r false
  | .until θ₁ θ₂, off =>
    let r := off + θ₂.tokens.length + θ₁.tokens.length
    let a₁ := tokEval L x u θ₁ (off + θ₂.tokens.length)
    let b₁ := tokEval L x u θ₂ off
    let ur := u.getD r false
    let ur' := u'.getD r false
    let dr := d.getD r false
    let dr' := d'.getD r false
    tokStepOk L L' x u d x' u' d' dEmpty θ₂ off &&
      tokStepOk L L' x u d x' u' d' dEmpty θ₁ (off + θ₂.tokens.length) &&
      !x.getD r false && !x'.getD r false &&
      (ur == (b₁ || (a₁ && ur'))) &&
      (dr' == if dEmpty then ur' else (dr && !b₁))

@[simp]
theorem tokEval_top (L : List ℕ) (x u : List Bool) (off : ℕ) :
    tokEval L x u .top off = true :=
  rfl

@[simp]
theorem tokEval_atom (L : List ℕ) (x u : List Bool) (p off : ℕ) :
    tokEval L x u (.atom p) off = L.contains p :=
  rfl

@[simp]
theorem tokEval_neg (L : List ℕ) (x u : List Bool) (θ₁ : LTLFormula ℕ) (off : ℕ) :
    tokEval L x u (.neg θ₁) off = !tokEval L x u θ₁ off :=
  rfl

@[simp]
theorem tokEval_and (L : List ℕ) (x u : List Bool) (θ₁ θ₂ : LTLFormula ℕ) (off : ℕ) :
    tokEval L x u (.and θ₁ θ₂) off =
      (tokEval L x u θ₁ (off + θ₂.tokens.length) && tokEval L x u θ₂ off) :=
  rfl

@[simp]
theorem tokEval_next (L : List ℕ) (x u : List Bool) (θ₁ : LTLFormula ℕ) (off : ℕ) :
    tokEval L x u (.next θ₁) off = x.getD (off + θ₁.tokens.length) false :=
  rfl

@[simp]
theorem tokEval_until (L : List ℕ) (x u : List Bool) (θ₁ θ₂ : LTLFormula ℕ) (off : ℕ) :
    tokEval L x u (.until θ₁ θ₂) off =
      u.getD (off + θ₂.tokens.length + θ₁.tokens.length) false :=
  rfl

theorem tokCanonOk_top (x u : List Bool) (off : ℕ) :
    tokCanonOk x u .top off = (!x.getD off false && !u.getD off false) :=
  rfl

theorem tokCanonOk_atom (x u : List Bool) (p off : ℕ) :
    tokCanonOk x u (.atom p) off = (!x.getD off false && !u.getD off false) :=
  rfl

theorem tokCanonOk_neg (x u : List Bool) (θ₁ : LTLFormula ℕ) (off : ℕ) :
    tokCanonOk x u (.neg θ₁) off =
      (tokCanonOk x u θ₁ off &&
        !x.getD (off + θ₁.tokens.length) false &&
        !u.getD (off + θ₁.tokens.length) false) :=
  rfl

theorem tokCanonOk_and (x u : List Bool) (θ₁ θ₂ : LTLFormula ℕ) (off : ℕ) :
    tokCanonOk x u (.and θ₁ θ₂) off =
      (tokCanonOk x u θ₂ off &&
        tokCanonOk x u θ₁ (off + θ₂.tokens.length) &&
        !x.getD (off + θ₂.tokens.length + θ₁.tokens.length) false &&
        !u.getD (off + θ₂.tokens.length + θ₁.tokens.length) false) :=
  rfl

theorem tokCanonOk_next (x u : List Bool) (θ₁ : LTLFormula ℕ) (off : ℕ) :
    tokCanonOk x u (.next θ₁) off =
      (tokCanonOk x u θ₁ off && !u.getD (off + θ₁.tokens.length) false) :=
  rfl

theorem tokCanonOk_until (x u : List Bool) (θ₁ θ₂ : LTLFormula ℕ) (off : ℕ) :
    tokCanonOk x u (.until θ₁ θ₂) off =
      (tokCanonOk x u θ₂ off &&
        tokCanonOk x u θ₁ (off + θ₂.tokens.length) &&
        !x.getD (off + θ₂.tokens.length + θ₁.tokens.length) false) :=
  rfl

theorem tokStepOk_top (L L' : List ℕ) (x u d x' u' d' : List Bool) (dEmpty : Bool) (off : ℕ) :
    tokStepOk L L' x u d x' u' d' dEmpty .top off =
      (!x.getD off false && !u.getD off false && !d.getD off false &&
        !x'.getD off false && !u'.getD off false && !d'.getD off false) :=
  rfl

theorem tokStepOk_atom (L L' : List ℕ) (x u d x' u' d' : List Bool) (dEmpty : Bool) (p off : ℕ) :
    tokStepOk L L' x u d x' u' d' dEmpty (.atom p) off =
      (!x.getD off false && !u.getD off false && !d.getD off false &&
        !x'.getD off false && !u'.getD off false && !d'.getD off false) :=
  rfl

theorem tokStepOk_neg (L L' : List ℕ) (x u d x' u' d' : List Bool) (dEmpty : Bool)
    (θ₁ : LTLFormula ℕ) (off : ℕ) :
    tokStepOk L L' x u d x' u' d' dEmpty (.neg θ₁) off =
      (tokStepOk L L' x u d x' u' d' dEmpty θ₁ off &&
        !x.getD (off + θ₁.tokens.length) false &&
        !u.getD (off + θ₁.tokens.length) false &&
        !d.getD (off + θ₁.tokens.length) false &&
        !x'.getD (off + θ₁.tokens.length) false &&
        !u'.getD (off + θ₁.tokens.length) false &&
        !d'.getD (off + θ₁.tokens.length) false) :=
  rfl

theorem tokStepOk_and (L L' : List ℕ) (x u d x' u' d' : List Bool) (dEmpty : Bool)
    (θ₁ θ₂ : LTLFormula ℕ) (off : ℕ) :
    tokStepOk L L' x u d x' u' d' dEmpty (.and θ₁ θ₂) off =
      (tokStepOk L L' x u d x' u' d' dEmpty θ₂ off &&
        tokStepOk L L' x u d x' u' d' dEmpty θ₁ (off + θ₂.tokens.length) &&
        !x.getD (off + θ₂.tokens.length + θ₁.tokens.length) false &&
        !u.getD (off + θ₂.tokens.length + θ₁.tokens.length) false &&
        !d.getD (off + θ₂.tokens.length + θ₁.tokens.length) false &&
        !x'.getD (off + θ₂.tokens.length + θ₁.tokens.length) false &&
        !u'.getD (off + θ₂.tokens.length + θ₁.tokens.length) false &&
        !d'.getD (off + θ₂.tokens.length + θ₁.tokens.length) false) :=
  rfl

theorem tokStepOk_next (L L' : List ℕ) (x u d x' u' d' : List Bool) (dEmpty : Bool)
    (θ₁ : LTLFormula ℕ) (off : ℕ) :
    tokStepOk L L' x u d x' u' d' dEmpty (.next θ₁) off =
      (tokStepOk L L' x u d x' u' d' dEmpty θ₁ off &&
        (x.getD (off + θ₁.tokens.length) false == tokEval L' x' u' θ₁ off) &&
        !u.getD (off + θ₁.tokens.length) false &&
        !d.getD (off + θ₁.tokens.length) false &&
        !u'.getD (off + θ₁.tokens.length) false &&
        !d'.getD (off + θ₁.tokens.length) false) :=
  rfl

theorem tokStepOk_until (L L' : List ℕ) (x u d x' u' d' : List Bool) (dEmpty : Bool)
    (θ₁ θ₂ : LTLFormula ℕ) (off : ℕ) :
    tokStepOk L L' x u d x' u' d' dEmpty (.until θ₁ θ₂) off =
      (tokStepOk L L' x u d x' u' d' dEmpty θ₂ off &&
        tokStepOk L L' x u d x' u' d' dEmpty θ₁ (off + θ₂.tokens.length) &&
        !x.getD (off + θ₂.tokens.length + θ₁.tokens.length) false &&
        !x'.getD (off + θ₂.tokens.length + θ₁.tokens.length) false &&
        (u.getD (off + θ₂.tokens.length + θ₁.tokens.length) false ==
          (tokEval L x u θ₂ off ||
            (tokEval L x u θ₁ (off + θ₂.tokens.length) &&
              u'.getD (off + θ₂.tokens.length + θ₁.tokens.length) false))) &&
        (d'.getD (off + θ₂.tokens.length + θ₁.tokens.length) false ==
          if dEmpty then u'.getD (off + θ₂.tokens.length + θ₁.tokens.length) false
          else (d.getD (off + θ₂.tokens.length + θ₁.tokens.length) false &&
            !tokEval L x u θ₂ off))) :=
  rfl

private lemma zipIdx_append {α : Type*} (l₁ l₂ : List α) (off : ℕ) :
    (l₁ ++ l₂).zipIdx off = l₁.zipIdx off ++ l₂.zipIdx (off + l₁.length) := by
  induction l₁ generalizing off with
  | nil => simp
  | cons a l₁ ih =>
    simp only [List.cons_append, List.zipIdx_cons, ih, List.length_cons]
    rw [show off + 1 + l₁.length = off + (l₁.length + 1) by omega]

/-- Correctness of the single-state initial fold `initScanStep`. -/
theorem foldl_initScanStep (L : List ℕ) (x u : List Bool) (θ : LTLFormula ℕ) (off : ℕ)
    (st : List Bool) (ok : Bool) :
    (θ.tokens.reverse.zipIdx off).foldl (initScanStep L x u) (st, ok) =
      (tokEval L x u θ off :: st, ok && tokCanonOk x u θ off) := by
  induction θ generalizing off st ok with
  | top =>
    simp [LTLFormula.tokens, initScanStep, initScanStepAt, tokEval, tokCanonOk, Bool.and_assoc]
  | atom p =>
    simp [LTLFormula.tokens, initScanStep, initScanStepAt, tokEval, tokCanonOk, Bool.and_assoc]
  | neg θ₁ ih =>
    simp only [LTLFormula.tokens, List.reverse_cons, zipIdx_append, List.length_reverse,
      List.foldl_append, ih, List.zipIdx_singleton, List.foldl_cons, List.foldl_nil,
      initScanStep, initScanStepAt, List.headD_cons, List.tail_cons, tokEval, tokCanonOk,
      Bool.and_assoc]
  | and θ₁ θ₂ ih₁ ih₂ =>
    simp only [LTLFormula.tokens, List.reverse_cons, List.reverse_append, zipIdx_append,
      List.length_append, List.length_reverse, List.foldl_append, ih₂, ih₁,
      List.zipIdx_singleton, List.foldl_cons, List.foldl_nil, initScanStep, initScanStepAt,
      List.headD_cons, List.tail_cons, tokEval, tokCanonOk, Bool.and_assoc, Nat.add_assoc]
  | next θ₁ ih =>
    simp only [LTLFormula.tokens, List.reverse_cons, zipIdx_append, List.length_reverse,
      List.foldl_append, ih, List.zipIdx_singleton, List.foldl_cons, List.foldl_nil,
      initScanStep, initScanStepAt, List.tail_cons, tokEval, tokCanonOk, Bool.and_assoc]
  | «until» θ₁ θ₂ ih₁ ih₂ =>
    simp only [LTLFormula.tokens, List.reverse_cons, List.reverse_append, zipIdx_append,
      List.length_append, List.length_reverse, List.foldl_append, ih₂, ih₁,
      List.zipIdx_singleton, List.foldl_cons, List.foldl_nil, initScanStep, initScanStepAt,
      List.tail_cons, tokEval, tokCanonOk, Bool.and_assoc, Nat.add_assoc]

/-- Correctness of the two-state breakpoint fold `scanStep`. -/
theorem foldl_scanStep (L L' : List ℕ) (x u d x' u' d' : List Bool) (dEmpty : Bool)
    (θ : LTLFormula ℕ) (off : ℕ) (st₁ st₂ : List Bool) (ok : Bool) :
    (θ.tokens.reverse.zipIdx off).foldl (scanStep L L' x u d x' u' d' dEmpty) (st₁, st₂, ok) =
      (tokEval L x u θ off :: st₁,
        tokEval L' x' u' θ off :: st₂,
        ok && tokStepOk L L' x u d x' u' d' dEmpty θ off) := by
  induction θ generalizing off st₁ st₂ ok with
  | top =>
    simp [LTLFormula.tokens, scanStep, scanStepAt, tokEval, tokStepOk, Bool.and_assoc]
  | atom p =>
    simp [LTLFormula.tokens, scanStep, scanStepAt, tokEval, tokStepOk, Bool.and_assoc]
  | neg θ₁ ih =>
    simp only [LTLFormula.tokens, List.reverse_cons, zipIdx_append, List.length_reverse,
      List.foldl_append, ih, List.zipIdx_singleton, List.foldl_cons, List.foldl_nil,
      scanStep, scanStepAt, List.headD_cons, List.tail_cons, tokEval, tokStepOk, Bool.and_assoc]
  | and θ₁ θ₂ ih₁ ih₂ =>
    simp only [LTLFormula.tokens, List.reverse_cons, List.reverse_append, zipIdx_append,
      List.length_append, List.length_reverse, List.foldl_append, ih₂, ih₁,
      List.zipIdx_singleton, List.foldl_cons, List.foldl_nil, scanStep, scanStepAt,
      List.headD_cons, List.tail_cons, tokEval, tokStepOk, Bool.and_assoc, Nat.add_assoc]
  | next θ₁ ih =>
    simp only [LTLFormula.tokens, List.reverse_cons, zipIdx_append, List.length_reverse,
      List.foldl_append, ih, List.zipIdx_singleton, List.foldl_cons, List.foldl_nil,
      scanStep, scanStepAt, List.headD_cons, List.tail_cons, tokEval, tokStepOk, Bool.and_assoc]
  | «until» θ₁ θ₂ ih₁ ih₂ =>
    simp only [LTLFormula.tokens, List.reverse_cons, List.reverse_append, zipIdx_append,
      List.length_append, List.length_reverse, List.foldl_append, ih₂, ih₁,
      List.zipIdx_singleton, List.foldl_cons, List.foldl_nil, scanStep, scanStepAt,
      List.headD_cons, List.tail_cons, tokEval, tokStepOk, Bool.and_assoc, Nat.add_assoc]

/-- Semantic expansion of `checkProdStep` from an initial configuration. -/
theorem checkProdStep_init_iff (I : MCInstance) (c c' : ProdCfg) (hinit : c.isInit = true) :
    checkProdStep I c c' = true ↔
      c = initCfg ∧ c'.isInit = false ∧ c'.stateIdx = I.1.init ∧
        I.1.init < I.1.labels.length ∧
        c'.xBits.length = I.2.tokens.length ∧
        c'.uBits.length = I.2.tokens.length ∧
        c'.dBits.length = I.2.tokens.length ∧
        (c'.dBits.all fun b => !b) = true ∧
        tokCanonOk c'.xBits c'.uBits I.2 0 = true ∧
        tokEval (I.1.labels.getD c'.stateIdx []) c'.xBits c'.uBits I.2 0 = false := by
  simp only [checkProdStep, hinit, ite_true, foldl_initScanStep, Bool.true_and,
    List.headD_cons, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  tauto

/-- Semantic expansion of `checkProdStep` from a non-initial configuration. -/
theorem checkProdStep_nonInit_iff (I : MCInstance) (c c' : ProdCfg)
    (hinit : c.isInit = false) :
    checkProdStep I c c' = true ↔
      c'.isInit = false ∧
        c.stateIdx < I.1.labels.length ∧
        c'.stateIdx < I.1.labels.length ∧
        (∃ t ∈ I.1.transitions, t.1 = c.stateIdx ∧ t.2.2 = c'.stateIdx) ∧
        c.xBits.length = I.2.tokens.length ∧
        c.uBits.length = I.2.tokens.length ∧
        c.dBits.length = I.2.tokens.length ∧
        c'.xBits.length = I.2.tokens.length ∧
        c'.uBits.length = I.2.tokens.length ∧
        c'.dBits.length = I.2.tokens.length ∧
        tokStepOk
          (I.1.labels.getD c.stateIdx []) (I.1.labels.getD c'.stateIdx [])
          c.xBits c.uBits c.dBits c'.xBits c'.uBits c'.dBits
          (c.dBits.all fun b => !b) I.2 0 = true := by
  simp only [checkProdStep, hinit, Bool.false_eq_true, ite_false, foldl_scanStep, Bool.true_and,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true]
  tauto

theorem checkProdStep_target_isInit_false {I : MCInstance} {c c' : ProdCfg}
    (h : checkProdStep I c c' = true) : c'.isInit = false := by
  cases hc : c.isInit
  · exact ((checkProdStep_nonInit_iff I c c' hc).mp h).1
  · exact ((checkProdStep_init_iff I c c' hc).mp h).2.1

/-! ### Linear Bit-Length Bounds on `ProdCfg` -/

/-- Bit-length budget for `encProdCfg` as a linear function of `(encMCInstance I).length`. -/
@[expose] def cfgBudget (I : MCInstance) : ℕ :=
  7 * (encMCInstance I).length + 7

private lemma length_labels_le_encMCInstance (I : MCInstance) :
    I.1.labels.length ≤ (encMCInstance I).length := by
  have h1 : I.1.labels.length ≤ (encList (encList encNat) I.1.labels).length :=
    length_le_length_encList (encList encNat) I.1.labels
  have h2 : (encList (encList encNat) I.1.labels).length ≤ (encFinProcess I.1).length :=
    encFinProcess_labels_length_le I.1
  have h3 : (encFinProcess I.1).length ≤ (encMCInstance I).length := by
    simp only [encMCInstance, length_encPair]
    omega
  omega

private lemma length_tokens_le_encMCInstance (I : MCInstance) :
    I.2.tokens.length ≤ (encMCInstance I).length := by
  have h1 := length_tokens_le_encLTL I.2
  have h2 : (encLTL I.2).length ≤ (encMCInstance I).length := by
    simp only [encMCInstance, length_encPair]
    omega
  omega

/-- The canonical initial configuration fits within `cfgBudget I`. -/
theorem length_encProdCfg_initCfg_le (I : MCInstance) :
    (encProdCfg initCfg).length ≤ cfgBudget I := by
  simp only [encProdCfg_apply, encProdCfgFields, initCfg, length_encPair, encBool_apply,
    encUnary_apply, encBits_apply, List.length_singleton, List.length_replicate, List.length_nil,
    cfgBudget]
  omega

/-- Any configuration with in-range `stateIdx` and token-length bit vectors fits within
`cfgBudget I`. -/
theorem length_encProdCfg_le_of_bounds {I : MCInstance} {c : ProdCfg}
    (hs : c.stateIdx < I.1.labels.length)
    (hx : c.xBits.length = I.2.tokens.length)
    (hu : c.uBits.length = I.2.tokens.length)
    (hd : c.dBits.length = I.2.tokens.length) :
    (encProdCfg c).length ≤ cfgBudget I := by
  have hL := length_labels_le_encMCInstance I
  have hN := length_tokens_le_encMCInstance I
  rw [cfgBudget, encProdCfg_apply]
  simp only [encProdCfgFields, length_encPair, encBool_apply, encUnary_apply,
    encBits_apply, List.length_singleton, List.length_replicate, hx, hu, hd] at hL hN ⊢
  omega

/-- Any configuration appearing as source or target of `checkProdStep` fits within `cfgBudget I`. -/
theorem length_encProdCfg_le_of_step {I : MCInstance} {c c' : ProdCfg}
    (h : checkProdStep I c c' = true) :
    (encProdCfg c).length ≤ cfgBudget I ∧ (encProdCfg c').length ≤ cfgBudget I := by
  cases hc : c.isInit
  · obtain ⟨_, hs, hs', _, hx, hu, hd, hx', hu', hd', _⟩ :=
      (checkProdStep_nonInit_iff I c c' hc).mp h
    exact ⟨length_encProdCfg_le_of_bounds hs hx hu hd,
      length_encProdCfg_le_of_bounds hs' hx' hu' hd'⟩
  · obtain ⟨rfl, _, hs', hinit_lt, hx', hu', hd', _, _, _⟩ :=
      (checkProdStep_init_iff I c c' hc).mp h
    exact ⟨length_encProdCfg_initCfg_le I,
      length_encProdCfg_le_of_bounds (hs' ▸ hinit_lt) hx' hu' hd'⟩

/-- Every configuration reachable from `initCfg` fits within `cfgBudget I`. -/
theorem length_encProdCfg_le_of_reachable {I : MCInstance} {c : ProdCfg}
    (hr : Relation.ReflTransGen (fun a b => checkProdStep I a b = true) initCfg c) :
    (encProdCfg c).length ≤ cfgBudget I := by
  induction hr with
  | refl => exact length_encProdCfg_initCfg_le I
  | @tail _ _ _ hstep _ => exact (length_encProdCfg_le_of_step hstep).2

end Papers.arxiv_2605_01721
