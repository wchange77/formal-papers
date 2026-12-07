module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Logan Kenwright, Partha Roop, Sobhan
   Chatterjee, Nathan Allen, "Synchronous Observers Revisited for Runtime Verification of Lustre
   Using STL", arXiv:2608.12693, https://arxiv.org/abs/2608.12693. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12693.LeafObserver

/-!
# Bounded Observer Synthesis, Soundness & Completeness, and Unbounded `□` Shift Register

This module formalizes Sections 4.3–4.4 and Section 5 of Kenwright, Roop, Chatterjee, and Allen
(`arXiv:2608.12693`):

- **Intermediate-until latch construction (Section 4.3, lines 638–646)**: literal latch
  `interUntilLatchLiteral` / `interUntilAggLiteral` with its exact invariant and 1-tick-lag
  counterexample (`interUntilAggLiteral_counterexample_lag`), plus the 0-lag repair
  (`interUntilAgg`) proved equivalent to `untilPair` on atomic preconditions.
- **Algorithm 1 (`alg:synth`, `main.tex:650–675`)**: recursive bounded-observer synthesis
  `synthObserver` and its finite-state Mealy-machine compilation `synthMealy` composing
  `untilLeafMealy` leaves with Kleene aggregation nodes.
- **Lemma 2 (`lem:convergence`, `lem:causality`)**: observer monotonicity in
  `Cslib.Logic.Kleene.Value.InfoLE`, convergence at the horizon `t + φ.horizon`, prefix causality,
  and early-justification independence from still-unknown children.
- **Lemma 3 (`lem:substitution`, observer form)**: `synthObserver_substAtom`.
- **Theorem 1 (`thm:soundness-completeness`)**: `synthObserver_sound_and_complete` and
  `synthMealy_sound_and_complete`, together with mutual exclusion (Property 1), soundness w.r.t.
  LTL₃ (Definition 6), and Boolean SSTL collapse at/after the horizon.
- **Section 5 & Algorithm 2 (`alg:shift`, `main.tex:736–793`)**:
  - Literal per-leaf shift register `shiftRegLeafLiteral` (`main.tex:765–769`) with its exact
    domain theorem (`1 ≤ lo ≤ hi ≤ H`, `t ≥ H`) and boundary counterexamples (`lo = 0` and
    warm-up ticks `t < H`).
  - Repaired per-leaf shift register `shiftRegLeaf` and `(H + 1)`-slot Boolean Mealy machine
    `shiftRegLeafMealy` matching Table 1 state counts (`shiftRegStateCount`).
  - General `(H + 1)`-slot shift-register Mealy observer `unboundedAlwaysMealy` for `□(φ)` over
    arbitrary well-formed bounded inner SSTL formulas `φ`, proving `unboundedAlwaysMealy_correct`.
-/

public section

namespace Papers.arxiv_2608_12693

universe u

open Cslib
open Cslib.Logic

/-! ### Section 4.3: Intermediate-Until Latch Construction (Lines 638–646) -/

/-- Literal frozen-alive latch `latch_j` from Section 4.3 (`main.tex:642–644`):
`latch_j = true -> (if n > j then pre(latch_j) else av)`. -/
def interUntilLatchLiteral (psi : ℕ → Bool) (iStart j : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
      if j < n + 1 then interUntilLatchLiteral psi iStart j n
      else untilLeafAlive psi iStart (n + 1)

/-- Exact closed-form invariant for `interUntilLatchLiteral`: it holds at tick `n` iff `psi` held
on every active tick strictly before `min n j`. -/
theorem interUntilLatchLiteral_eq_true_iff (psi : ℕ → Bool) (iStart j n : ℕ) :
    interUntilLatchLiteral psi iStart j n = true ↔
      ∀ m, iStart ≤ m → m < min n j → psi m = true := by
  induction n with
  | zero =>
    simp [interUntilLatchLiteral]
  | succ k ih =>
    unfold interUntilLatchLiteral
    split_ifs with hlt
    · rw [ih]
      have hmin : min (k + 1) j = min k j := by omega
      rw [hmin]
    · rw [untilLeafAlive_eq_true_iff]
      have hmin : min (k + 1) j = k + 1 := by omega
      rw [hmin]

/-- Literal intermediate-until aggregation from Section 4.3 (`main.tex:645–646`):
`ap = ⋁_j (latch_j ∧ inner_pos_j)` and `an = ⋀_j (¬latch_j ∨ inner_neg_j)`. -/
def interUntilAggLiteral (psi : ℕ → Bool) (inner : ℕ → ℕ → VerdictPair)
    (t a b n : ℕ) : VerdictPair :=
  ⟨anyIcc a b (fun i ↦ interUntilLatchLiteral psi t (t + i) n && (inner (t + i) n).pos),
   allIcc a b (fun i ↦ !interUntilLatchLiteral psi t (t + i) n || (inner (t + i) n).neg)⟩

/-- **Formalization Note Counterexample (Section 4.3, `main.tex:640–646`)**: because `av` uses
`pre(psi)`, when `psi(0) = false` on `psi U_{[2,4]} (◇_{[1,2]} q)`, at tick `n = 0` Definition 8
(`eq:until-neg`) is already `def_false`, whereas `interUntilAggLiteral` emits `an = false` and
lags by 1 tick until `n = 1`. -/
theorem interUntilAggLiteral_counterexample_lag :
    let s : ωSequence (Bool → Bool) := ⟨fun _ _ ↦ false⟩
    let inner := fun k m ↦ explicitPair s k m (.eventually 1 2 (.atom true))
    (interUntilAggLiteral (fun k ↦ s k false) inner 0 2 4 0).neg = false ∧
      (interUntilAggLiteral (fun k ↦ s k false) inner 0 2 4 1).neg = true ∧
      (explicitPair s 0 0
        (.bUntil 2 4 (.atom false) (.eventually 1 2 (.atom true)))).neg = true := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : ∀ i, 2 ≤ i → i ≤ 4 → interUntilLatchLiteral (fun _ ↦ false) 0 i 0 = true := by
      intro i _ _; rfl
    have hn0 : (explicitPair (⟨fun _ _ ↦ false⟩ : ωSequence (Bool → Bool)) 2 0
        (.eventually 1 2 (.atom true))).neg = false := by
      cases h : (explicitPair (⟨fun _ _ ↦ false⟩ : ωSequence (Bool → Bool)) 2 0
          (.eventually 1 2 (.atom true))).neg
      · rfl
      · rw [explicitPair_eq_explicitPairEnv, explicitPairEnv_eventually_neg_iff] at h
        have h1 := h 1 le_rfl (by omega)
        simp [atomEnv_of_gt] at h1
    unfold interUntilAggLiteral
    dsimp only
    cases hall : allIcc 2 4 (fun i ↦
        !interUntilLatchLiteral (fun _ ↦ false) 0 (0 + i) 0 ||
          (explicitPair (⟨fun _ _ ↦ false⟩ : ωSequence (Bool → Bool)) (0 + i) 0
            (.eventually 1 2 (.atom true))).neg)
    · rfl
    · rw [allIcc_eq_true_iff] at hall
      have h2 := hall 2 le_rfl (by omega)
      simp only [Nat.zero_add, h0 2 le_rfl (by omega), Bool.not_true, Bool.false_or] at h2
      rw [hn0] at h2
      exact absurd h2 (by decide)
  · unfold interUntilAggLiteral
    dsimp only
    rw [allIcc_eq_true_iff]
    intro i ha hb
    have hl : interUntilLatchLiteral (fun _ ↦ false) 0 i 1 = false := by
      cases h : interUntilLatchLiteral (fun _ ↦ false) 0 i 1
      · rfl
      · rw [interUntilLatchLiteral_eq_true_iff] at h
        have h0 := h 0 le_rfl (by omega)
        exact absurd h0 (by decide)
    simp [hl]
  · rw [explicitPair_bUntil, untilPair_neg, untilNeg_eq_true_iff]
    left
    refine ⟨0, by omega, by simp [atomEnv_of_le], fun i hlo hhi ↦ by omega⟩

/-- Zero-lag positive latch for atomic precondition `psi` frozen at offset `j`: holds at tick `n`
iff every active tick `m ∈ [iStart, j)` has been observed (`m ≤ n`) and satisfies `psi m`. -/
def interUntilLatchPos (psi : ℕ → Bool) (iStart j n : ℕ) : Bool :=
  allIco iStart j (fun m ↦ decide (m ≤ n) && psi m)

/-- Zero-lag negative latch for atomic precondition `psi` frozen at offset `j`: holds at tick `n`
iff some observed active tick `m ∈ [iStart, j)` (`m ≤ n`) already falsified `psi m`. -/
def interUntilLatchNeg (psi : ℕ → Bool) (iStart j n : ℕ) : Bool :=
  !allIco iStart j (fun m ↦ !decide (m ≤ n) || psi m)

/-- Zero-lag intermediate-until aggregation for an atomic precondition `psi` and an arbitrary
three-valued inner observer `inner`. -/
def interUntilAgg (psi : ℕ → Bool) (inner : ℕ → ℕ → VerdictPair)
    (t a b n : ℕ) : VerdictPair :=
  ⟨anyIcc a b (fun i ↦ interUntilLatchPos psi t (t + i) n && (inner (t + i) n).pos),
   allIcc a b (fun i ↦ interUntilLatchNeg psi t (t + i) n || (inner (t + i) n).neg)⟩

/-- The zero-lag intermediate-until latch agrees exactly with `untilPair` (Definition 8) at every
tick `n`. -/
theorem interUntilAgg_eq_untilPair (psi : ℕ → Bool) (inner : ℕ → ℕ → VerdictPair)
    (t a b n : ℕ) :
    interUntilAgg psi inner t a b n =
      untilPair (fun k ↦ if k ≤ n then VerdictPair.ofBool (psi k) else VerdictPair.unknown)
        (fun k ↦ inner k n) a b t := by
  ext
  · rw [Bool.eq_iff_iff, untilPair_pos, untilPos_eq_true_iff]
    unfold interUntilAgg interUntilLatchPos
    simp only [anyIcc_eq_true_iff, Bool.and_eq_true, allIco_eq_true_iff]
    constructor
    · rintro ⟨i, ha, hb, hψ, hφ⟩
      refine ⟨i, ha, hb, hφ, fun j hj ↦ ?_⟩
      obtain ⟨hle, hpsi⟩ := hψ (t + j) (by omega) (by omega)
      simp only [decide_eq_true_eq] at hle
      simp [hle, hpsi]
    · rintro ⟨i, ha, hb, hφ, hψ⟩
      refine ⟨i, ha, hb, fun m hge hlt ↦ ?_, hφ⟩
      have hj := hψ (m - t) (by omega)
      have hsub : t + (m - t) = m := by omega
      rw [hsub] at hj
      by_cases hle : m ≤ n
      · simp only [hle, ↓reduceIte, VerdictPair.pos_ofBool] at hj
        simp [hle, hj]
      · simp [hle] at hj
  · rw [Bool.eq_iff_iff, untilPair_neg, untilNeg_eq_true_iff_kleeneDual]
    unfold interUntilAgg interUntilLatchNeg
    simp only [allIcc_eq_true_iff, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, allIco_eq_true_iff]
    constructor
    · intro hall i ha hb
      rcases hall i ha hb with hnot | hφ
      · right
        push Not at hnot
        obtain ⟨m, hge, hlt, hfalse⟩ := hnot
        have hle : m ≤ n := of_decide_eq_true hfalse.1
        have hpsif : psi m = false := by
          cases hm : psi m
          · rfl
          · exact absurd hm hfalse.2
        refine ⟨m - t, by omega, ?_⟩
        have hsub : t + (m - t) = m := by omega
        rw [hsub]
        simp [hle, hpsif]
      · exact Or.inl hφ
    · intro hall i ha hb
      rcases hall i ha hb with hφ | ⟨j, hj, hψ⟩
      · exact Or.inr hφ
      · left
        intro htrue
        have hm := htrue (t + j) (by omega) (by omega)
        by_cases hle : t + j ≤ n
        · simp only [hle, ↓reduceIte, VerdictPair.neg_ofBool, Bool.not_eq_true'] at hψ
          simp [hle, hψ] at hm
        · simp [hle] at hψ

/-! ### Section 4.3: Algorithm 1 (`alg:synth`) Bounded Observer Synthesis -/

/-- Recursive bounded-observer synthesis (Algorithm 1, `alg:synth`, `main.tex:650–675`):
returns the `(pos, neg)` verdict pair of formula `φ` anchored at tick `t` and observed at tick `n`
on trace `s`. Innermost temporal operators over atoms dispatch directly to `untilLeaf`; outer
`□`/`◇` unroll copies across `[a, b]` with Kleene aggregation; general `U` combines precondition
and postcondition observers via `untilPair`; Boolean connectives apply Kleene rules. -/
def synthObserver {Atom : Type u} :
    SSTLFormula Atom → ℕ → ωSequence (Atom → Bool) → ℕ → VerdictPair
  | .top, _, _, _ => VerdictPair.defTrue
  | .atom p, t, s, n => atomEnv s p t n
  | .neg χ, t, s, n => (synthObserver χ t s n).kNot
  | .and χ₁ χ₂, t, s, n => (synthObserver χ₁ t s n).kAnd (synthObserver χ₂ t s n)
  | .or χ₁ χ₂, t, s, n => (synthObserver χ₁ t s n).kOr (synthObserver χ₂ t s n)
  | .eventually a b (.atom p), t, s, n =>
      untilLeaf (fun k ↦ s k p) (fun _ ↦ true) (t + a) (t + b) t n
  | .eventually a b χ, t, s, n =>
      ⟨anyIcc a b (fun i ↦ (synthObserver χ (t + i) s n).pos),
       allIcc a b (fun i ↦ (synthObserver χ (t + i) s n).neg)⟩
  | .always a b (.atom p), t, s, n =>
      (untilLeaf (fun k ↦ !(s k p)) (fun _ ↦ true) (t + a) (t + b) t n).kNot
  | .always a b χ, t, s, n =>
      ⟨allIcc a b (fun i ↦ (synthObserver χ (t + i) s n).pos),
       anyIcc a b (fun i ↦ (synthObserver χ (t + i) s n).neg)⟩
  | .bUntil a b (.atom p₁) (.atom p₂), t, s, n =>
      untilLeaf (fun k ↦ s k p₂) (fun k ↦ s k p₁) (t + a) (t + b) t n
  | .bUntil a b ψ φ, t, s, n =>
      untilPair (fun k ↦ synthObserver ψ k s n) (fun k ↦ synthObserver φ k s n) a b t

@[simp] theorem synthObserver_bUntil_atom {Atom : Type u} (a b : ℕ) (p₁ p₂ : Atom)
    (t : ℕ) (s : ωSequence (Atom → Bool)) (n : ℕ) :
    synthObserver (.bUntil a b (.atom p₁) (.atom p₂)) t s n =
      untilLeaf (fun k ↦ s k p₂) (fun k ↦ s k p₁) (t + a) (t + b) t n := by rfl

/-- Helper: Kleene `◇` aggregation equals `explicitPair` of `eventually` when children match. -/
private theorem aggEventually_eq_explicit {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t n a b : ℕ) (χ : SSTLFormula Atom) (f : ℕ → VerdictPair)
    (hf : ∀ k, f k = explicitPair s k n χ) :
    VerdictPair.mk (anyIcc a b (fun i ↦ (f (t + i)).pos))
      (allIcc a b (fun i ↦ (f (t + i)).neg)) =
      explicitPair s t n (.eventually a b χ) := by
  ext
  · rw [Bool.eq_iff_iff, anyIcc_eq_true_iff, explicitPair_eq_explicitPairEnv,
      explicitPairEnv_eventually_pos_iff]
    simp only [hf, explicitPair_eq_explicitPairEnv]
  · rw [Bool.eq_iff_iff, allIcc_eq_true_iff, explicitPair_eq_explicitPairEnv,
      explicitPairEnv_eventually_neg_iff]
    simp only [hf, explicitPair_eq_explicitPairEnv]

/-- Helper: Kleene `□` aggregation equals `explicitPair` of `always` when children match. -/
private theorem aggAlways_eq_explicit {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t n a b : ℕ) (χ : SSTLFormula Atom) (f : ℕ → VerdictPair)
    (hf : ∀ k, f k = explicitPair s k n χ) :
    VerdictPair.mk (allIcc a b (fun i ↦ (f (t + i)).pos))
      (anyIcc a b (fun i ↦ (f (t + i)).neg)) =
      explicitPair s t n (.always a b χ) := by
  ext
  · rw [Bool.eq_iff_iff, allIcc_eq_true_iff, explicitPair_eq_explicitPairEnv,
      explicitPairEnv_always_pos_iff]
    simp only [hf, explicitPair_eq_explicitPairEnv]
  · rw [Bool.eq_iff_iff, anyIcc_eq_true_iff, explicitPair_eq_explicitPairEnv,
      explicitPairEnv_always_neg_iff]
    simp only [hf, explicitPair_eq_explicitPairEnv]

/-- **Theorem 1 (`thm:soundness-completeness`, `main.tex:715–721`)**: for every well-formed
bounded SSTL formula `φ`, trace `s`, anchor tick `t`, and observation tick `n`, the synthesized
observer's verdict pair `(pos, neg)` equals the explicit three-valued semantics of Definition 8
(`def:explicit-semantics`). -/
theorem synthObserver_sound_and_complete {Atom : Type u} {φ : SSTLFormula Atom}
    (hφ : φ.WellFormed) (t : ℕ) (s : ωSequence (Atom → Bool)) (n : ℕ) :
    synthObserver φ t s n = explicitPair s t n φ := by
  induction φ generalizing t with
  | top => simp [synthObserver]
  | atom p => simp [synthObserver]
  | neg χ ih =>
    rw [STLFormula.wellFormed_neg_iff] at hφ
    simp only [synthObserver, explicitPair_neg]
    rw [ih hφ t]
  | and χ₁ χ₂ ih₁ ih₂ =>
    rw [STLFormula.wellFormed_and_iff] at hφ
    simp only [synthObserver, explicitPair_and]
    rw [ih₁ hφ.1 t, ih₂ hφ.2 t]
  | or χ₁ χ₂ ih₁ ih₂ =>
    rw [STLFormula.wellFormed_or_iff] at hφ
    simp only [synthObserver, explicitPair_or]
    rw [ih₁ hφ.1 t, ih₂ hφ.2 t]
  | eventually a b χ ih =>
    rw [STLFormula.wellFormed_eventually_iff] at hφ
    cases χ with
    | atom p => exact untilLeaf_correct_eventually_atom s p t a b n hφ.1
    | top => exact aggEventually_eq_explicit s t n a b _ _ (ih hφ.2)
    | neg _ => exact aggEventually_eq_explicit s t n a b _ _ (ih hφ.2)
    | and _ _ => exact aggEventually_eq_explicit s t n a b _ _ (ih hφ.2)
    | or _ _ => exact aggEventually_eq_explicit s t n a b _ _ (ih hφ.2)
    | always _ _ _ => exact aggEventually_eq_explicit s t n a b _ _ (ih hφ.2)
    | eventually _ _ _ => exact aggEventually_eq_explicit s t n a b _ _ (ih hφ.2)
    | bUntil _ _ _ _ => exact aggEventually_eq_explicit s t n a b _ _ (ih hφ.2)
  | always a b χ ih =>
    rw [STLFormula.wellFormed_always_iff] at hφ
    cases χ with
    | atom p => exact untilLeaf_correct_always_atom s p t a b n hφ.1
    | top => exact aggAlways_eq_explicit s t n a b _ _ (ih hφ.2)
    | neg _ => exact aggAlways_eq_explicit s t n a b _ _ (ih hφ.2)
    | and _ _ => exact aggAlways_eq_explicit s t n a b _ _ (ih hφ.2)
    | or _ _ => exact aggAlways_eq_explicit s t n a b _ _ (ih hφ.2)
    | always _ _ _ => exact aggAlways_eq_explicit s t n a b _ _ (ih hφ.2)
    | eventually _ _ _ => exact aggAlways_eq_explicit s t n a b _ _ (ih hφ.2)
    | bUntil _ _ _ _ => exact aggAlways_eq_explicit s t n a b _ _ (ih hφ.2)
  | bUntil a b ψ φ ihψ ihφ =>
    rw [STLFormula.wellFormed_bUntil_iff] at hφ
    have hcomb : ∀ (ψ' φ' : SSTLFormula Atom),
        (∀ k, synthObserver ψ' k s n = explicitPair s k n ψ') →
        (∀ k, synthObserver φ' k s n = explicitPair s k n φ') →
        untilPair (fun k ↦ synthObserver ψ' k s n) (fun k ↦ synthObserver φ' k s n) a b t =
          explicitPair s t n (.bUntil a b ψ' φ') := by
      intro ψ' φ' h1 h2
      rw [explicitPair_bUntil]
      congr 1 <;> funext k
      · exact h1 k
      · exact h2 k
    cases ψ with
    | atom p₁ =>
      cases φ with
      | atom p₂ => exact untilLeaf_correct_bUntil_atom s p₁ p₂ t a b n hφ.1
      | top => exact hcomb _ _ (ihψ hφ.2.1) (ihφ hφ.2.2)
      | neg _ => exact hcomb _ _ (ihψ hφ.2.1) (ihφ hφ.2.2)
      | and _ _ => exact hcomb _ _ (ihψ hφ.2.1) (ihφ hφ.2.2)
      | or _ _ => exact hcomb _ _ (ihψ hφ.2.1) (ihφ hφ.2.2)
      | always _ _ _ => exact hcomb _ _ (ihψ hφ.2.1) (ihφ hφ.2.2)
      | eventually _ _ _ => exact hcomb _ _ (ihψ hφ.2.1) (ihφ hφ.2.2)
      | bUntil _ _ _ _ => exact hcomb _ _ (ihψ hφ.2.1) (ihφ hφ.2.2)
    | top => exact hcomb _ _ (ihψ hφ.2.1) (ihφ hφ.2.2)
    | neg _ => exact hcomb _ _ (ihψ hφ.2.1) (ihφ hφ.2.2)
    | and _ _ => exact hcomb _ _ (ihψ hφ.2.1) (ihφ hφ.2.2)
    | or _ _ => exact hcomb _ _ (ihψ hφ.2.1) (ihφ hφ.2.2)
    | always _ _ _ => exact hcomb _ _ (ihψ hφ.2.1) (ihφ hφ.2.2)
    | eventually _ _ _ => exact hcomb _ _ (ihψ hφ.2.1) (ihφ hφ.2.2)
    | bUntil _ _ _ _ => exact hcomb _ _ (ihψ hφ.2.1) (ihφ hφ.2.2)

/-! ### Finite-State Mealy-Machine Realization of Algorithm 1 -/

/-- State of a single atomic-predicate observer watching tick `t` (tick counter + latched verdict).
-/
@[ext] structure AtomObsState where
  /-- Current tick counter. -/
  tick : ℕ
  /-- Latched verdict once tick `t` has been observed (`unknown` before tick `t`). -/
  verdict : VerdictPair
  deriving DecidableEq, Repr

/-- Mealy machine observing an atomic predicate `p` at fixed anchor tick `t`. -/
def atomMealy {Atom : Type u} (p : Atom) (t : ℕ) :
    MealyMachine AtomObsState (Atom → Bool) VerdictPair where
  init := ⟨0, VerdictPair.unknown⟩
  step q x :=
    let v' := if q.tick = t then VerdictPair.ofBool (x p) else q.verdict
    (⟨q.tick + 1, v'⟩, v')

theorem atomMealy_stateAt_eq {Atom : Type u} (p : Atom) (t : ℕ)
    (s : ωSequence (Atom → Bool)) (n : ℕ) :
    (atomMealy p t).stateAt s n =
      ⟨n, if t < n then VerdictPair.ofBool (s t p) else VerdictPair.unknown⟩ := by
  induction n with
  | zero =>
    rw [MealyMachine.stateAt_zero]
    simp [atomMealy]
  | succ k ih =>
    rw [MealyMachine.stateAt_succ, ih]
    simp only [atomMealy]
    by_cases hkt : k = t
    · subst hkt
      simp
    · by_cases hlt : t < k
      · have hlt' : t < k + 1 := by omega
        simp [hkt, hlt, hlt']
      · have hnot : ¬ t < k + 1 := by omega
        simp [hkt, hlt, hnot]

theorem atomMealy_outputAt_eq {Atom : Type u} (p : Atom) (t : ℕ)
    (s : ωSequence (Atom → Bool)) (n : ℕ) :
    (atomMealy p t).outputAt s n = atomEnv s p t n := by
  rw [MealyMachine.outputAt_eq, atomMealy_stateAt_eq]
  simp only [atomMealy]
  by_cases hnt : n = t
  · subst hnt
    simp [atomEnv_of_le]
  · by_cases hlt : t < n
    · simp [hnt, hlt, atomEnv_of_le s p (Nat.le_of_lt hlt)]
    · have hgt : n < t := by omega
      simp [hnt, hlt, atomEnv_of_gt s p hgt]

/-- A synthesized family of finite-register Mealy-machine observers parameterized by anchor tick
`t : ℕ`, sharing a single state space `State` determined solely by the formula tree (Algorithm 1,
`alg:synth`). -/
structure ObserverFamily (Atom : Type u) where
  /-- Register state space of the synthesized observer. -/
  State : Type
  /-- Mealy-machine observer anchored at tick `t`. -/
  machine : ℕ → MealyMachine State (Atom → Bool) VerdictPair

/-- Helper computing `anyIcc` from a `Fin (b + 1 - a)`-indexed array of child verdicts. -/
private def finAny (a b : ℕ) (f : Fin (b + 1 - a) → Bool) : Bool :=
  if a ≤ b then (List.finRange (b + 1 - a)).any f else false

/-- Helper computing `allIcc` from a `Fin (b + 1 - a)`-indexed array of child verdicts. -/
private def finAll (a b : ℕ) (f : Fin (b + 1 - a) → Bool) : Bool :=
  if a ≤ b then (List.finRange (b + 1 - a)).all f else true

private theorem finAny_eq_anyIcc (a b : ℕ) (g : ℕ → Bool) :
    finAny a b (fun d ↦ g (a + d.val)) = anyIcc a b g := by
  rw [Bool.eq_iff_iff, anyIcc_eq_true_iff]
  unfold finAny
  split_ifs with h
  · simp only [List.any_eq_true, List.mem_finRange, true_and]
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨a + d.val, by omega, by omega, hd⟩
    · rintro ⟨i, ha, hb, hi⟩
      exact ⟨⟨i - a, by omega⟩, by simpa [Nat.add_sub_cancel' ha] using hi⟩
  · constructor
    · intro hf; exact absurd hf (by decide)
    · rintro ⟨i, ha, hb, _⟩; omega

private theorem finAll_eq_allIcc (a b : ℕ) (g : ℕ → Bool) :
    finAll a b (fun d ↦ g (a + d.val)) = allIcc a b g := by
  rw [Bool.eq_iff_iff, allIcc_eq_true_iff]
  unfold finAll
  split_ifs with h
  · simp only [List.all_eq_true, List.mem_finRange, true_implies]
    constructor
    · intro hall i ha hb
      have hd := hall ⟨i - a, by omega⟩
      simpa [Nat.add_sub_cancel' ha] using hd
    · intro hall d
      exact hall (a + d.val) (by omega) (by omega)
  · constructor
    · intro _ i ha hb; omega
    · intro _; rfl

/-- Mealy-machine combinator unrolling `◇_{[a,b]}` over an indexed family of child observers. -/
private def mealyEventually {Q : Type} {In : Type u} (a b t : ℕ)
    (M : ℕ → MealyMachine Q In VerdictPair) :
    MealyMachine (Fin (b + 1 - a) → Q) In VerdictPair where
  init := fun d ↦ (M (t + (a + d.val))).init
  step q x :=
    let res := fun d : Fin (b + 1 - a) ↦ (M (t + (a + d.val))).step (q d) x
    (fun d ↦ (res d).1,
     ⟨finAny a b (fun d ↦ (res d).2.pos), finAll a b (fun d ↦ (res d).2.neg)⟩)

/-- Mealy-machine combinator unrolling `□_{[a,b]}` over an indexed family of child observers. -/
private def mealyAlways {Q : Type} {In : Type u} (a b t : ℕ)
    (M : ℕ → MealyMachine Q In VerdictPair) :
    MealyMachine (Fin (b + 1 - a) → Q) In VerdictPair where
  init := fun d ↦ (M (t + (a + d.val))).init
  step q x :=
    let res := fun d : Fin (b + 1 - a) ↦ (M (t + (a + d.val))).step (q d) x
    (fun d ↦ (res d).1,
     ⟨finAll a b (fun d ↦ (res d).2.pos), finAny a b (fun d ↦ (res d).2.neg)⟩)

/-- Mealy-machine combinator unrolling `ψ U_{[a,b]} φ` over indexed precondition/postcondition
families. -/
private def mealyUntil {Q₁ Q₂ : Type} {In : Type u} (a b t : ℕ)
    (Mψ : ℕ → MealyMachine Q₁ In VerdictPair)
    (Mφ : ℕ → MealyMachine Q₂ In VerdictPair) :
    MealyMachine ((Fin b → Q₁) × (Fin (b + 1 - a) → Q₂)) In VerdictPair where
  init := (fun j ↦ (Mψ (t + j.val)).init, fun d ↦ (Mφ (t + (a + d.val))).init)
  step q x :=
    let rψ := fun j : Fin b ↦ (Mψ (t + j.val)).step (q.1 j) x
    let rφ := fun d : Fin (b + 1 - a) ↦ (Mφ (t + (a + d.val))).step (q.2 d) x
    let vψ : ℕ → VerdictPair := fun k ↦
      if h : k - t < b then (rψ ⟨k - t, h⟩).2 else VerdictPair.unknown
    let vφ : ℕ → VerdictPair := fun k ↦
      if h : k - (t + a) < b + 1 - a then (rφ ⟨k - (t + a), h⟩).2 else VerdictPair.unknown
    ((fun j ↦ (rψ j).1, fun d ↦ (rφ d).1), untilPair vψ vφ a b t)

/-- Helper showing `untilPair` depends on `ψ` only on indices `t + j` (`j < b`) and on `φ` only
on indices `t + i` (`a ≤ i ≤ b`). -/
private theorem untilPair_congr {ψ₁ ψ₂ φ₁ φ₂ : ℕ → VerdictPair} {a b t : ℕ}
    (hψ : ∀ j < b, ψ₁ (t + j) = ψ₂ (t + j))
    (hφ : ∀ i, a ≤ i → i ≤ b → φ₁ (t + i) = φ₂ (t + i)) :
    untilPair ψ₁ φ₁ a b t = untilPair ψ₂ φ₂ a b t := by
  ext
  · rw [Bool.eq_iff_iff, untilPair_pos, untilPair_pos, untilPos_eq_true_iff, untilPos_eq_true_iff]
    constructor
    · rintro ⟨i, ha, hb, h1, h2⟩
      exact ⟨i, ha, hb, hφ i ha hb ▸ h1, fun j hj ↦ hψ j (by omega) ▸ h2 j hj⟩
    · rintro ⟨i, ha, hb, h1, h2⟩
      exact ⟨i, ha, hb, (hφ i ha hb).symm ▸ h1, fun j hj ↦ (hψ j (by omega)).symm ▸ h2 j hj⟩
  · rw [Bool.eq_iff_iff, untilPair_neg, untilPair_neg, untilNeg_eq_true_iff_kleeneDual,
      untilNeg_eq_true_iff_kleeneDual]
    constructor
    · intro hall i ha hb
      rcases hall i ha hb with h1 | ⟨j, hj, h2⟩
      · exact Or.inl (hφ i ha hb ▸ h1)
      · exact Or.inr ⟨j, hj, hψ j (by omega) ▸ h2⟩
    · intro hall i ha hb
      rcases hall i ha hb with h1 | ⟨j, hj, h2⟩
      · exact Or.inl ((hφ i ha hb).symm ▸ h1)
      · exact Or.inr ⟨j, hj, (hψ j (by omega)).symm ▸ h2⟩

private theorem mealyEventually_outputAt {Q : Type} {In : Type u} (a b t : ℕ)
    (M : ℕ → MealyMachine Q In VerdictPair) (f : ℕ → VerdictPair)
    (s : ωSequence In) (n : ℕ) (hf : ∀ k, (M k).outputAt s n = f k) :
    (mealyEventually a b t M).outputAt s n =
      ⟨anyIcc a b (fun i ↦ (f (t + i)).pos), allIcc a b (fun i ↦ (f (t + i)).neg)⟩ := by
  have hst : ∀ m, (mealyEventually a b t M).stateAt s m =
      fun d : Fin (b + 1 - a) ↦ (M (t + (a + d.val))).stateAt s m := by
    intro m
    induction m with
    | zero =>
      funext d
      rw [MealyMachine.stateAt_zero, MealyMachine.stateAt_zero]
      rfl
    | succ k ih =>
      funext d
      rw [MealyMachine.stateAt_succ, ih, MealyMachine.stateAt_succ]
      rfl
  rw [MealyMachine.outputAt_eq, hst n]
  simp only [mealyEventually, ← MealyMachine.outputAt_eq]
  have h1 : (fun d : Fin (b + 1 - a) ↦ ((M (t + (a + d.val))).outputAt s n).pos) =
      (fun d ↦ (f (t + (a + d.val))).pos) := funext (fun d ↦ congrArg VerdictPair.pos (hf _))
  have h2 : (fun d : Fin (b + 1 - a) ↦ ((M (t + (a + d.val))).outputAt s n).neg) =
      (fun d ↦ (f (t + (a + d.val))).neg) := funext (fun d ↦ congrArg VerdictPair.neg (hf _))
  rw [h1, h2, finAny_eq_anyIcc a b (fun i ↦ (f (t + i)).pos),
    finAll_eq_allIcc a b (fun i ↦ (f (t + i)).neg)]

private theorem mealyAlways_outputAt {Q : Type} {In : Type u} (a b t : ℕ)
    (M : ℕ → MealyMachine Q In VerdictPair) (f : ℕ → VerdictPair)
    (s : ωSequence In) (n : ℕ) (hf : ∀ k, (M k).outputAt s n = f k) :
    (mealyAlways a b t M).outputAt s n =
      ⟨allIcc a b (fun i ↦ (f (t + i)).pos), anyIcc a b (fun i ↦ (f (t + i)).neg)⟩ := by
  have hst : ∀ m, (mealyAlways a b t M).stateAt s m =
      fun d : Fin (b + 1 - a) ↦ (M (t + (a + d.val))).stateAt s m := by
    intro m
    induction m with
    | zero =>
      funext d
      rw [MealyMachine.stateAt_zero, MealyMachine.stateAt_zero]
      rfl
    | succ k ih =>
      funext d
      rw [MealyMachine.stateAt_succ, ih, MealyMachine.stateAt_succ]
      rfl
  rw [MealyMachine.outputAt_eq, hst n]
  simp only [mealyAlways, ← MealyMachine.outputAt_eq]
  have h1 : (fun d : Fin (b + 1 - a) ↦ ((M (t + (a + d.val))).outputAt s n).pos) =
      (fun d ↦ (f (t + (a + d.val))).pos) := funext (fun d ↦ congrArg VerdictPair.pos (hf _))
  have h2 : (fun d : Fin (b + 1 - a) ↦ ((M (t + (a + d.val))).outputAt s n).neg) =
      (fun d ↦ (f (t + (a + d.val))).neg) := funext (fun d ↦ congrArg VerdictPair.neg (hf _))
  rw [h1, h2, finAll_eq_allIcc a b (fun i ↦ (f (t + i)).pos),
    finAny_eq_anyIcc a b (fun i ↦ (f (t + i)).neg)]

private theorem mealyUntil_outputAt {Q₁ Q₂ : Type} {In : Type u} (a b t : ℕ)
    (Mψ : ℕ → MealyMachine Q₁ In VerdictPair) (Mφ : ℕ → MealyMachine Q₂ In VerdictPair)
    (fψ fφ : ℕ → VerdictPair) (s : ωSequence In) (n : ℕ)
    (hψ : ∀ k, (Mψ k).outputAt s n = fψ k) (hφ : ∀ k, (Mφ k).outputAt s n = fφ k) :
    (mealyUntil a b t Mψ Mφ).outputAt s n = untilPair fψ fφ a b t := by
  have hst : ∀ m, (mealyUntil a b t Mψ Mφ).stateAt s m =
      (fun j : Fin b ↦ (Mψ (t + j.val)).stateAt s m,
       fun d : Fin (b + 1 - a) ↦ (Mφ (t + (a + d.val))).stateAt s m) := by
    intro m
    induction m with
    | zero =>
      rw [MealyMachine.stateAt_zero]
      ext1
      · funext j; dsimp only; rw [MealyMachine.stateAt_zero]; rfl
      · funext d; dsimp only; rw [MealyMachine.stateAt_zero]; rfl
    | succ k ih =>
      rw [MealyMachine.stateAt_succ, ih]
      ext1
      · funext j; dsimp only; rw [MealyMachine.stateAt_succ]; rfl
      · funext d; dsimp only; rw [MealyMachine.stateAt_succ]; rfl
  rw [MealyMachine.outputAt_eq, hst n]
  simp only [mealyUntil, ← MealyMachine.outputAt_eq]
  apply untilPair_congr
  · intro j hj
    have hsub : t + j - t = j := Nat.add_sub_cancel_left t j
    simp only [hsub, hj, ↓reduceDIte]
    exact hψ (t + j)
  · intro i ha hb
    have hsub : t + i - (t + a) = i - a := by omega
    have hlt : i - a < b + 1 - a := by omega
    have hadd : a + (i - a) = i := by omega
    simp only [hsub, hlt, ↓reduceDIte, hadd]
    exact hφ (t + i)

/-- Helper Mealy combinator for negation. -/
private def mealyNeg {Q : Type} {In : Type u} (M : MealyMachine Q In VerdictPair) :
    MealyMachine Q In VerdictPair where
  init := M.init
  step q x := let r := M.step q x; (r.1, r.2.kNot)

/-- Helper Mealy combinator for Kleene conjunction. -/
private def mealyAnd {Q₁ Q₂ : Type} {In : Type u}
    (M₁ : MealyMachine Q₁ In VerdictPair) (M₂ : MealyMachine Q₂ In VerdictPair) :
    MealyMachine (Q₁ × Q₂) In VerdictPair where
  init := (M₁.init, M₂.init)
  step q x :=
    let r₁ := M₁.step q.1 x
    let r₂ := M₂.step q.2 x
    ((r₁.1, r₂.1), r₁.2.kAnd r₂.2)

/-- Helper Mealy combinator for Kleene disjunction. -/
private def mealyOr {Q₁ Q₂ : Type} {In : Type u}
    (M₁ : MealyMachine Q₁ In VerdictPair) (M₂ : MealyMachine Q₂ In VerdictPair) :
    MealyMachine (Q₁ × Q₂) In VerdictPair where
  init := (M₁.init, M₂.init)
  step q x :=
    let r₁ := M₁.step q.1 x
    let r₂ := M₂.step q.2 x
    ((r₁.1, r₂.1), r₁.2.kOr r₂.2)

private theorem mealyNeg_outputAt {Q : Type} {In : Type u}
    (M : MealyMachine Q In VerdictPair) (s : ωSequence In) (n : ℕ) :
    (mealyNeg M).outputAt s n = (M.outputAt s n).kNot := by
  have hst : ∀ m, (mealyNeg M).stateAt s m = M.stateAt s m := by
    intro m
    induction m with
    | zero => rw [MealyMachine.stateAt_zero, MealyMachine.stateAt_zero]; rfl
    | succ k ih => rw [MealyMachine.stateAt_succ, MealyMachine.stateAt_succ, ih]; rfl
  rw [MealyMachine.outputAt_eq, hst n, MealyMachine.outputAt_eq]
  rfl

private theorem mealyAnd_outputAt {Q₁ Q₂ : Type} {In : Type u}
    (M₁ : MealyMachine Q₁ In VerdictPair) (M₂ : MealyMachine Q₂ In VerdictPair)
    (s : ωSequence In) (n : ℕ) :
    (mealyAnd M₁ M₂).outputAt s n = (M₁.outputAt s n).kAnd (M₂.outputAt s n) := by
  have hst : ∀ m, (mealyAnd M₁ M₂).stateAt s m = (M₁.stateAt s m, M₂.stateAt s m) := by
    intro m
    induction m with
    | zero =>
      rw [MealyMachine.stateAt_zero, MealyMachine.stateAt_zero, MealyMachine.stateAt_zero]; rfl
    | succ k ih =>
      rw [MealyMachine.stateAt_succ, ih]
      ext1 <;> (dsimp only; rw [MealyMachine.stateAt_succ]; rfl)
  rw [MealyMachine.outputAt_eq, hst n, MealyMachine.outputAt_eq, MealyMachine.outputAt_eq]
  rfl

private theorem mealyOr_outputAt {Q₁ Q₂ : Type} {In : Type u}
    (M₁ : MealyMachine Q₁ In VerdictPair) (M₂ : MealyMachine Q₂ In VerdictPair)
    (s : ωSequence In) (n : ℕ) :
    (mealyOr M₁ M₂).outputAt s n = (M₁.outputAt s n).kOr (M₂.outputAt s n) := by
  have hst : ∀ m, (mealyOr M₁ M₂).stateAt s m = (M₁.stateAt s m, M₂.stateAt s m) := by
    intro m
    induction m with
    | zero =>
      rw [MealyMachine.stateAt_zero, MealyMachine.stateAt_zero, MealyMachine.stateAt_zero]; rfl
    | succ k ih =>
      rw [MealyMachine.stateAt_succ, ih]
      ext1 <;> (dsimp only; rw [MealyMachine.stateAt_succ]; rfl)
  rw [MealyMachine.outputAt_eq, hst n, MealyMachine.outputAt_eq, MealyMachine.outputAt_eq]
  rfl

/-- Compiles any bounded SSTL formula into an `ObserverFamily` whose finite-register Mealy
machines use `untilLeafMealy` on atomic leaves and Kleene combinators on composite nodes
(Algorithm 1, `alg:synth`). -/
def compileObserver {Atom : Type u} : SSTLFormula Atom → ObserverFamily Atom
  | .top => ⟨Unit, fun _ ↦ ⟨(), fun _ _ ↦ ((), VerdictPair.defTrue)⟩⟩
  | .atom p => ⟨AtomObsState, fun t ↦ atomMealy p t⟩
  | .neg χ =>
      let F := compileObserver χ
      ⟨F.State, fun t ↦ mealyNeg (F.machine t)⟩
  | .and χ₁ χ₂ =>
      let F₁ := compileObserver χ₁
      let F₂ := compileObserver χ₂
      ⟨F₁.State × F₂.State, fun t ↦ mealyAnd (F₁.machine t) (F₂.machine t)⟩
  | .or χ₁ χ₂ =>
      let F₁ := compileObserver χ₁
      let F₂ := compileObserver χ₂
      ⟨F₁.State × F₂.State, fun t ↦ mealyOr (F₁.machine t) (F₂.machine t)⟩
  | .eventually a b (.atom p) =>
      ⟨UntilLeafState, fun t ↦
        let L := untilLeafMealy (t + a) (t + b) t
        ⟨L.init, fun q x ↦ L.step q (x p, true)⟩⟩
  | .eventually a b χ =>
      let F := compileObserver χ
      ⟨Fin (b + 1 - a) → F.State, fun t ↦ mealyEventually a b t F.machine⟩
  | .always a b (.atom p) =>
      ⟨UntilLeafState, fun t ↦
        let L := untilLeafMealy (t + a) (t + b) t
        ⟨L.init, fun q x ↦ let r := L.step q (!(x p), true); (r.1, r.2.kNot)⟩⟩
  | .always a b χ =>
      let F := compileObserver χ
      ⟨Fin (b + 1 - a) → F.State, fun t ↦ mealyAlways a b t F.machine⟩
  | .bUntil a b (.atom p₁) (.atom p₂) =>
      ⟨UntilLeafState, fun t ↦
        let L := untilLeafMealy (t + a) (t + b) t
        ⟨L.init, fun q x ↦ L.step q (x p₂, x p₁)⟩⟩
  | .bUntil a b ψ φ =>
      let F₁ := compileObserver ψ
      let F₂ := compileObserver φ
      ⟨(Fin b → F₁.State) × (Fin (b + 1 - a) → F₂.State),
        fun t ↦ mealyUntil a b t F₁.machine F₂.machine⟩

/-- State space of the synthesized finite-register Mealy machine for `φ`. -/
abbrev SynthState {Atom : Type u} (φ : SSTLFormula Atom) : Type :=
  (compileObserver φ).State

/-- Executable finite-register Mealy machine synthesized from bounded SSTL formula `φ` anchored
at tick `t` (Definitions 4–5 & Algorithm 1, `alg:synth`). -/
abbrev synthMealy {Atom : Type u} (φ : SSTLFormula Atom) (t : ℕ) :
    MealyMachine (SynthState φ) (Atom → Bool) VerdictPair :=
  (compileObserver φ).machine t

/-- Helper relating a mapped-input `MealyMachine` to `untilLeafMealy`. -/
private theorem mapInput_stateAt {Q In₁ In₂ Out : Type*} (M : MealyMachine Q In₂ Out)
    (f : In₁ → In₂) (g : Out → Out) (s : ωSequence In₁) (n : ℕ) :
    (MealyMachine.mk M.init (fun q x ↦ let r := M.step q (f x); (r.1, g r.2))).stateAt s n =
      M.stateAt (s.map f) n := by
  induction n with
  | zero => rw [MealyMachine.stateAt_zero, MealyMachine.stateAt_zero]
  | succ k ih => rw [MealyMachine.stateAt_succ, MealyMachine.stateAt_succ, ih]; rfl

private theorem mapInput_outputAt {Q In₁ In₂ Out : Type*} (M : MealyMachine Q In₂ Out)
    (f : In₁ → In₂) (g : Out → Out) (s : ωSequence In₁) (n : ℕ) :
    (MealyMachine.mk M.init (fun q x ↦ let r := M.step q (f x); (r.1, g r.2))).outputAt s n =
      g (M.outputAt (s.map f) n) := by
  rw [MealyMachine.outputAt_eq, MealyMachine.outputAt_eq, mapInput_stateAt]
  rfl

/-- The finite-register Mealy machine `synthMealy φ t` produces the exact same verdict stream as
`synthObserver φ t` at every tick `n`. -/
theorem synthMealy_outputAt_eq {Atom : Type u} (φ : SSTLFormula Atom) (t : ℕ)
    (s : ωSequence (Atom → Bool)) (n : ℕ) :
    (synthMealy φ t).outputAt s n = synthObserver φ t s n := by
  induction φ generalizing t n with
  | top => rw [MealyMachine.outputAt_eq]; rfl
  | atom p => exact atomMealy_outputAt_eq p t s n
  | neg χ ih =>
    exact (mealyNeg_outputAt _ s n).trans (congrArg VerdictPair.kNot (ih t n))
  | and χ₁ χ₂ ih₁ ih₂ =>
    exact (mealyAnd_outputAt _ _ s n).trans (congrArg₂ VerdictPair.kAnd (ih₁ t n) (ih₂ t n))
  | or χ₁ χ₂ ih₁ ih₂ =>
    exact (mealyOr_outputAt _ _ s n).trans (congrArg₂ VerdictPair.kOr (ih₁ t n) (ih₂ t n))
  | eventually a b χ ih =>
    cases χ with
    | atom p =>
      have hm := mapInput_outputAt (untilLeafMealy (t + a) (t + b) t)
        (fun x : Atom → Bool ↦ (x p, true)) id s n
      rw [untilLeafMealy_outputAt_eq] at hm
      exact hm
    | top => exact mealyEventually_outputAt a b t _ _ s n (fun k ↦ ih k n)
    | neg _ => exact mealyEventually_outputAt a b t _ _ s n (fun k ↦ ih k n)
    | and _ _ => exact mealyEventually_outputAt a b t _ _ s n (fun k ↦ ih k n)
    | or _ _ => exact mealyEventually_outputAt a b t _ _ s n (fun k ↦ ih k n)
    | always _ _ _ => exact mealyEventually_outputAt a b t _ _ s n (fun k ↦ ih k n)
    | eventually _ _ _ => exact mealyEventually_outputAt a b t _ _ s n (fun k ↦ ih k n)
    | bUntil _ _ _ _ => exact mealyEventually_outputAt a b t _ _ s n (fun k ↦ ih k n)
  | always a b χ ih =>
    cases χ with
    | atom p =>
      have hm := mapInput_outputAt (untilLeafMealy (t + a) (t + b) t)
        (fun x : Atom → Bool ↦ (!(x p), true)) VerdictPair.kNot s n
      rw [untilLeafMealy_outputAt_eq] at hm
      exact hm
    | top => exact mealyAlways_outputAt a b t _ _ s n (fun k ↦ ih k n)
    | neg _ => exact mealyAlways_outputAt a b t _ _ s n (fun k ↦ ih k n)
    | and _ _ => exact mealyAlways_outputAt a b t _ _ s n (fun k ↦ ih k n)
    | or _ _ => exact mealyAlways_outputAt a b t _ _ s n (fun k ↦ ih k n)
    | always _ _ _ => exact mealyAlways_outputAt a b t _ _ s n (fun k ↦ ih k n)
    | eventually _ _ _ => exact mealyAlways_outputAt a b t _ _ s n (fun k ↦ ih k n)
    | bUntil _ _ _ _ => exact mealyAlways_outputAt a b t _ _ s n (fun k ↦ ih k n)
  | bUntil a b ψ φ ihψ ihφ =>
    cases ψ with
    | atom p₁ =>
      cases φ with
      | atom p₂ =>
        have hm := mapInput_outputAt (untilLeafMealy (t + a) (t + b) t)
          (fun x : Atom → Bool ↦ (x p₂, x p₁)) id s n
        rw [untilLeafMealy_outputAt_eq] at hm
        exact hm
      | top => exact mealyUntil_outputAt a b t _ _ _ _ s n (fun k ↦ ihψ k n) (fun k ↦ ihφ k n)
      | neg _ => exact mealyUntil_outputAt a b t _ _ _ _ s n (fun k ↦ ihψ k n) (fun k ↦ ihφ k n)
      | and _ _ => exact mealyUntil_outputAt a b t _ _ _ _ s n (fun k ↦ ihψ k n) (fun k ↦ ihφ k n)
      | or _ _ => exact mealyUntil_outputAt a b t _ _ _ _ s n (fun k ↦ ihψ k n) (fun k ↦ ihφ k n)
      | always _ _ _ =>
        exact mealyUntil_outputAt a b t _ _ _ _ s n (fun k ↦ ihψ k n) (fun k ↦ ihφ k n)
      | eventually _ _ _ =>
        exact mealyUntil_outputAt a b t _ _ _ _ s n (fun k ↦ ihψ k n) (fun k ↦ ihφ k n)
      | bUntil _ _ _ _ =>
        exact mealyUntil_outputAt a b t _ _ _ _ s n (fun k ↦ ihψ k n) (fun k ↦ ihφ k n)
    | top => exact mealyUntil_outputAt a b t _ _ _ _ s n (fun k ↦ ihψ k n) (fun k ↦ ihφ k n)
    | neg _ => exact mealyUntil_outputAt a b t _ _ _ _ s n (fun k ↦ ihψ k n) (fun k ↦ ihφ k n)
    | and _ _ => exact mealyUntil_outputAt a b t _ _ _ _ s n (fun k ↦ ihψ k n) (fun k ↦ ihφ k n)
    | or _ _ => exact mealyUntil_outputAt a b t _ _ _ _ s n (fun k ↦ ihψ k n) (fun k ↦ ihφ k n)
    | always _ _ _ =>
      exact mealyUntil_outputAt a b t _ _ _ _ s n (fun k ↦ ihψ k n) (fun k ↦ ihφ k n)
    | eventually _ _ _ =>
      exact mealyUntil_outputAt a b t _ _ _ _ s n (fun k ↦ ihψ k n) (fun k ↦ ihφ k n)
    | bUntil _ _ _ _ =>
      exact mealyUntil_outputAt a b t _ _ _ _ s n (fun k ↦ ihψ k n) (fun k ↦ ihφ k n)

/-- **Theorem 1 (`thm:soundness-completeness`, Mealy-machine form)**: the finite-register
synthesized observer `synthMealy φ t` equals `explicitPair s t n φ` at every tick `n`. -/
theorem synthMealy_sound_and_complete {Atom : Type u} {φ : SSTLFormula Atom}
    (hφ : φ.WellFormed) (t : ℕ) (s : ωSequence (Atom → Bool)) (n : ℕ) :
    (synthMealy φ t).outputAt s n = explicitPair s t n φ := by
  rw [synthMealy_outputAt_eq, synthObserver_sound_and_complete hφ]

/-! ### Observer-Level Corollaries: Property 1, Lemma 2, Lemma 3, and LTL₃ Soundness -/

/-- **Property 1 (`prop:kleene-invariant`)** for synthesized observers. -/
theorem synthObserver_valid {Atom : Type u} {φ : SSTLFormula Atom} (hφ : φ.WellFormed)
    (t : ℕ) (s : ωSequence (Atom → Bool)) (n : ℕ) :
    (synthObserver φ t s n).Valid := by
  rw [synthObserver_sound_and_complete hφ]
  exact explicitPair_valid s t n φ

/-- **Lemma 2 (`lem:convergence`, monotonicity)**: synthesized observer verdicts are monotone in
`Cslib.Logic.Kleene.Value.InfoLE` (`⊑`), changing at most once from `unknown` to a definitive
value and remaining constant thereafter. -/
theorem synthObserver_mono {Atom : Type u} {φ : SSTLFormula Atom} (hφ : φ.WellFormed)
    (t : ℕ) (s : ωSequence (Atom → Bool)) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    Kleene.Value.InfoLE (synthObserver φ t s n₁).toKleene (synthObserver φ t s n₂).toKleene := by
  rw [synthObserver_sound_and_complete hφ, synthObserver_sound_and_complete hφ,
    ← explicitVal_eq_toKleene, ← explicitVal_eq_toKleene]
  exact explicitVal_mono s t hn φ

/-- **Lemma 2 (`lem:convergence`, horizon convergence)**: from the horizon tick `t + φ.horizon`
onward, the synthesized observer equals `VerdictPair.ofBool (sstlSatBool s t φ)` and is constant.
-/
theorem synthObserver_eq_ofBool_of_horizon_le {Atom : Type u} {φ : SSTLFormula Atom}
    (hφ : φ.WellFormed) (t : ℕ) (s : ωSequence (Atom → Bool)) (n : ℕ)
    (h : t + φ.horizon ≤ n) :
    synthObserver φ t s n = VerdictPair.ofBool (sstlSatBool s t φ) := by
  rw [synthObserver_sound_and_complete hφ]
  exact explicitPair_eq_ofBool_of_horizon_le s t n φ h

/-- **Lemma 2 (`lem:causality`, prefix causality)**: the synthesized observer output at tick `n`
depends only on inputs at ticks `0, …, n`. -/
theorem synthObserver_causal {Atom : Type u} {φ : SSTLFormula Atom} (hφ : φ.WellFormed)
    (t : ℕ) {s₁ s₂ : ωSequence (Atom → Bool)} {n : ℕ} (h : ∀ k ≤ n, s₁ k = s₂ k) :
    synthObserver φ t s₁ n = synthObserver φ t s₂ n := by
  rw [synthObserver_sound_and_complete hφ, synthObserver_sound_and_complete hφ]
  exact explicitPair_prefix_causal h t φ

/-- **Soundness w.r.t. Definition 6 (`def:three-valued`)**: every definitive verdict emitted by
`synthObserver` holds on all infinite continuations of the observed prefix `s.take (n + 1)`. -/
theorem synthObserver_sound_ltl3 {Atom : Type u} {φ : SSTLFormula Atom} (hφ : φ.WellFormed)
    (t : ℕ) (s : ωSequence (Atom → Bool)) (n : ℕ) :
    Kleene.Value.InfoLE (synthObserver φ t s n).toKleene (ltl3Verdict (s.take (n + 1)) t φ) := by
  rw [synthObserver_sound_and_complete hφ, ← explicitVal_eq_toKleene]
  exact explicitVal_infoLE_ltl3Verdict s t n φ

/-- **Lemma 3 (`lem:substitution`, observer form)**: substituting a synthesized child observer
for atom `a` inside `φ` produces the exact synthesized observer verdict of `φ.substAtom a χ`. -/
theorem synthObserver_substAtom {Atom : Type u} [DecidableEq Atom]
    {φ χ : SSTLFormula Atom} (hφ : φ.WellFormed) (hχ : χ.WellFormed)
    (a : Atom) (s : ωSequence (Atom → Bool)) (t n : ℕ) :
    explicitPairEnv (Function.update (atomEnv s) a (fun k m ↦ synthObserver χ k s m)) t n φ =
      synthObserver (φ.substAtom a χ) t s n := by
  rw [synthObserver_sound_and_complete (hφ.substAtom hχ)]
  exact explicitPair_substAtom s φ χ a (fun k m ↦ synthObserver χ k s m)
    (fun k m ↦ synthObserver_sound_and_complete hχ k s m) t n

/-! ### Section 5: Unbounded Outer `□` via Shift Register (`alg:shift`) -/

/-- Literal per-leaf shift-register accumulator `f_k(t)` from Section 5 (`main.tex:765–769`):
`f_0 = false`, `f_k = false -> pre(f_{k-1}) or (lo ≤ k ≤ hi and φ)`. -/
def shiftRegLeafLiteral (phi : ℕ → Bool) (lo hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | _ + 1, 0 => false
  | k + 1, t + 1 =>
      shiftRegLeafLiteral phi lo hi k t ||
        (decide (lo ≤ k + 1) && decide (k + 1 ≤ hi) && phi (t + 1))

/-- Exact invariant for `shiftRegLeafLiteral`: for `k ≤ t`, `f_k(t)` holds iff some offset
`m ∈ [1, k] ∩ [lo, hi]` witnessed `phi (t - k + m)`. -/
theorem shiftRegLeafLiteral_eq_true_iff (phi : ℕ → Bool) (lo hi k t : ℕ) (hkt : k ≤ t) :
    shiftRegLeafLiteral phi lo hi k t = true ↔
      ∃ m, 1 ≤ m ∧ m ≤ k ∧ lo ≤ m ∧ m ≤ hi ∧ phi (t - k + m) = true := by
  induction k generalizing t with
  | zero =>
    simp only [shiftRegLeafLiteral, Bool.false_eq_true, false_iff, not_exists]
    rintro m ⟨h1, hle, _⟩
    omega
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      simp only [shiftRegLeafLiteral, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        ih t (by omega)]
      have hsub : t + 1 - (k + 1) = t - k := by omega
      rw [hsub]
      constructor
      · rintro (⟨m, h1, hmk, hlo, hhi, hφ⟩ | ⟨⟨hlo, hhi⟩, hφ⟩)
        · exact ⟨m, h1, Nat.le_succ_of_le hmk, hlo, hhi, hφ⟩
        · refine ⟨k + 1, by omega, le_rfl, hlo, hhi, ?_⟩
          have heq : t - k + (k + 1) = t + 1 := by omega
          rwa [heq]
      · rintro ⟨m, h1, hmk, hlo, hhi, hφ⟩
        by_cases hle : m ≤ k
        · exact Or.inl ⟨m, h1, hle, hlo, hhi, hφ⟩
        · have heq : m = k + 1 := by omega
          subst heq
          have heq' : t - k + (k + 1) = t + 1 := by omega
          rw [heq'] at hφ
          exact Or.inr ⟨⟨hlo, hhi⟩, hφ⟩

/-- Exact domain theorem for literal `shiftRegLeafLiteral`: whenever `1 ≤ lo ≤ hi ≤ H` and
`H ≤ t`, slot `H` gives the exact `◇_{[lo,hi]}` witness for the copy started at `t - H`. -/
theorem shiftRegLeafLiteral_exact_of_pos (phi : ℕ → Bool) (lo hi H t : ℕ)
    (hlo : 1 ≤ lo) (hhi : hi ≤ H) (hHt : H ≤ t) :
    shiftRegLeafLiteral phi lo hi H t = true ↔
      ∃ m, lo ≤ m ∧ m ≤ hi ∧ phi (t - H + m) = true := by
  rw [shiftRegLeafLiteral_eq_true_iff phi lo hi H t hHt]
  constructor
  · rintro ⟨m, _, _, h1, h2, hφ⟩; exact ⟨m, h1, h2, hφ⟩
  · rintro ⟨m, h1, h2, hφ⟩; exact ⟨m, by omega, by omega, h1, h2, hφ⟩

/-- **Formalization Note Counterexample 3a (`main.tex:765–769`)**: when `lo = 0, hi = 1, H = 1`
and `phi 0 = true, phi 1 = false`, literal `f_1(1) = false` even though the copy started at
`t - H = 0` witnesses `phi 0 = true` inside `[0, 1]`. -/
theorem shiftRegLeafLiteral_counterexample_lo_zero :
    let phi : ℕ → Bool := fun n ↦ decide (n = 0)
    shiftRegLeafLiteral phi 0 1 1 1 = false ∧ (∃ m, 0 ≤ m ∧ m ≤ 1 ∧ phi (1 - 1 + m) = true) := by
  refine ⟨by rfl, ⟨0, le_rfl, by omega, rfl⟩⟩

/-- **Formalization Note Counterexample 3b (`main.tex:765–769, 786`)**: during warm-up ticks
`t < H` (here `lo = 1, hi = 1, H = 1, t = 0`), literal `f_H(t) = false` even when `phi` is
identically `true`, confirming that the outer `□` latch must guard slot `H` by `H ≤ t`. -/
theorem shiftRegLeafLiteral_counterexample_warmup :
    shiftRegLeafLiteral (fun _ ↦ true) 1 1 1 0 = false := by
  rfl

/-- Repaired per-leaf shift-register accumulator handling `lo = 0` cleanly. -/
def shiftRegLeaf (phi : ℕ → Bool) (lo hi : ℕ) : ℕ → ℕ → Bool
  | 0, t => decide (lo ≤ 0) && decide (0 ≤ hi) && phi t
  | _ + 1, 0 => false
  | k + 1, t + 1 =>
      shiftRegLeaf phi lo hi k t ||
        (decide (lo ≤ k + 1) && decide (k + 1 ≤ hi) && phi (t + 1))

/-- Exact invariant for repaired `shiftRegLeaf` for all `0 ≤ lo ≤ hi ≤ H` and `t ≥ H`. -/
theorem shiftRegLeaf_eq_true_iff (phi : ℕ → Bool) (lo hi k t : ℕ) (hkt : k ≤ t) :
    shiftRegLeaf phi lo hi k t = true ↔
      ∃ m ≤ k, lo ≤ m ∧ m ≤ hi ∧ phi (t - k + m) = true := by
  induction k generalizing t with
  | zero =>
    simp only [shiftRegLeaf, Bool.and_eq_true, decide_eq_true_eq, Nat.sub_zero]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hφ⟩
      exact ⟨0, le_rfl, hlo, hhi, hφ⟩
    · rintro ⟨m, hm0, hlo, hhi, hφ⟩
      have heq : m = 0 := Nat.eq_zero_of_le_zero hm0
      subst heq
      exact ⟨⟨hlo, hhi⟩, hφ⟩
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      simp only [shiftRegLeaf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        ih t (by omega)]
      have hsub : t + 1 - (k + 1) = t - k := by omega
      rw [hsub]
      constructor
      · rintro (⟨m, hmk, hlo, hhi, hφ⟩ | ⟨⟨hlo, hhi⟩, hφ⟩)
        · exact ⟨m, Nat.le_succ_of_le hmk, hlo, hhi, hφ⟩
        · refine ⟨k + 1, le_rfl, hlo, hhi, ?_⟩
          have heq : t - k + (k + 1) = t + 1 := by omega
          rwa [heq]
      · rintro ⟨m, hmk, hlo, hhi, hφ⟩
        by_cases hle : m ≤ k
        · exact Or.inl ⟨m, hle, hlo, hhi, hφ⟩
        · have heq : m = k + 1 := by omega
          subst heq
          have heq' : t - k + (k + 1) = t + 1 := by omega
          rw [heq'] at hφ
          exact Or.inr ⟨⟨hlo, hhi⟩, hφ⟩

/-- Exact `(H + 1)`-slot Boolean register `MealyMachine` realizing `shiftRegLeaf` (Section 5 &
Table 1: `H + 1` Boolean registers per leaf). -/
def shiftRegLeafMealy (lo hi H : ℕ) : MealyMachine (Fin (H + 1) → Bool) Bool Bool where
  init := fun _ ↦ false
  step reg x :=
    let nextReg : Fin (H + 1) → Bool := fun k ↦
      match h : k.val with
      | 0 => decide (lo ≤ 0) && decide (0 ≤ hi) && x
      | m + 1 =>
          reg ⟨m, by have := k.isLt; omega⟩ ||
            (decide (lo ≤ m + 1) && decide (m + 1 ≤ hi) && x)
    (nextReg, nextReg ⟨H, Nat.lt_succ_self H⟩)

/-- State invariant connecting the `(H + 1)`-slot Boolean Mealy machine `shiftRegLeafMealy` to
`shiftRegLeaf` for every populated slot `k < t`. -/
theorem shiftRegLeafMealy_stateAt_eq (lo hi H : ℕ) (s : ωSequence Bool) (t : ℕ)
    (k : Fin (H + 1)) (hk : k.val < t) :
    (shiftRegLeafMealy lo hi H).stateAt s t k =
      shiftRegLeaf (fun m ↦ s m) lo hi k.val (t - 1) := by
  induction t generalizing k with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ t ih =>
    rw [MealyMachine.stateAt_succ]
    rcases k with ⟨kv, hkl⟩
    cases kv with
    | zero =>
      change (decide (lo ≤ 0) && decide (0 ≤ hi) && s t) = shiftRegLeaf (fun m ↦ s m) lo hi 0 t
      rfl
    | succ m =>
      cases t with
      | zero => simp at hk
      | succ t' =>
        have hm : m < t' + 1 := by simp at hk; omega
        change ((shiftRegLeafMealy lo hi H).stateAt s (t' + 1) ⟨m, by omega⟩ ||
          (decide (lo ≤ m + 1) && decide (m + 1 ≤ hi) && s (t' + 1))) =
          shiftRegLeaf (fun j ↦ s j) lo hi (m + 1) (t' + 1)
        rw [ih ⟨m, by omega⟩ hm]
        rfl

/-- For every tick `t ≥ H`, the `(H + 1)`-slot Boolean shift-register Mealy machine
`shiftRegLeafMealy` outputs `shiftRegLeaf` at slot `H`, witnessing `∃ m ∈ [lo, hi], s (t - H + m)`
for all `0 ≤ lo ≤ hi ≤ H`. -/
theorem shiftRegLeafMealy_outputAt_eq (lo hi H : ℕ) (s : ωSequence Bool) (t : ℕ) (hHt : H ≤ t) :
    (shiftRegLeafMealy lo hi H).outputAt s t = shiftRegLeaf (fun m ↦ s m) lo hi H t := by
  have h1 : (shiftRegLeafMealy lo hi H).outputAt s t =
      (shiftRegLeafMealy lo hi H).stateAt s (t + 1) ⟨H, Nat.lt_succ_self H⟩ := by
    rw [MealyMachine.outputAt_eq, MealyMachine.stateAt_succ]
    rfl
  rw [h1, shiftRegLeafMealy_stateAt_eq lo hi H s (t + 1) ⟨H, Nat.lt_succ_self H⟩ (by omega)]
  rfl

/-- Boolean register count `Leaves × (H + 1)` for a shift-register observer (Table 1). -/
def shiftRegStateCount {Atom : Type u} (φ : SSTLFormula Atom) : ℕ :=
  φ.leafCount * (φ.horizon + 1)

theorem shiftRegStateCount_eq {Atom : Type u} (φ : SSTLFormula Atom) :
    shiftRegStateCount φ = φ.leafCount * (φ.horizon + 1) := by rfl

/-- Shift-invariance of discrete SSTL satisfaction under `ωSequence.drop`. -/
theorem sstlSat_drop_iff {Atom : Type u} (s : ωSequence (Atom → Bool)) (k t : ℕ)
    (φ : SSTLFormula Atom) :
    sstlSat (s.drop k) t φ ↔ sstlSat s (k + t) φ := by
  induction φ generalizing t with
  | top => simp [sstlSat_top]
  | atom p =>
    simp only [sstlSat_atom_iff, ωSequence.get_drop]
  | neg φ ih =>
    simp only [sstlSat_neg_iff, ih t]
  | and φ ψ ih₁ ih₂ =>
    simp only [sstlSat_and_iff, ih₁ t, ih₂ t]
  | or φ ψ ih₁ ih₂ =>
    simp only [sstlSat_or_iff, ih₁ t, ih₂ t]
  | always a b φ ih =>
    simp only [sstlSat_always_iff]
    constructor
    · intro hall t' hlo hhi
      have h1 := hall (t' - k) (by omega) (by omega)
      rw [ih] at h1
      have hsub : k + (t' - k) = t' := by omega
      rwa [hsub] at h1
    · intro hall t' hlo hhi
      rw [ih]
      exact hall (k + t') (by omega) (by omega)
  | eventually a b φ ih =>
    simp only [sstlSat_eventually_iff]
    constructor
    · rintro ⟨t', hlo, hhi, hsat⟩
      rw [ih] at hsat
      exact ⟨k + t', by omega, by omega, hsat⟩
    · rintro ⟨t', hlo, hhi, hsat⟩
      refine ⟨t' - k, by omega, by omega, ?_⟩
      rw [ih]
      have hsub : k + (t' - k) = t' := by omega
      rwa [hsub]
  | bUntil a b ψ φ ihψ ihφ =>
    simp only [sstlSat_bUntil_iff]
    constructor
    · rintro ⟨t', hlo, hhi, hφ, hψ⟩
      rw [ihφ] at hφ
      refine ⟨k + t', by omega, by omega, hφ, fun t'' hge hlt ↦ ?_⟩
      have h1 := hψ (t'' - k) (by omega) (by omega)
      rw [ihψ] at h1
      have hsub : k + (t'' - k) = t'' := by omega
      rwa [hsub] at h1
    · rintro ⟨t', hlo, hhi, hφ, hψ⟩
      refine ⟨t' - k, by omega, by omega, ?_, fun t'' hge hlt ↦ ?_⟩
      · rw [ihφ]
        have hsub : k + (t' - k) = t' := by omega
        rwa [hsub]
      · rw [ihψ]
        exact hψ (k + t'') (by omega) (by omega)

/-- State of the `(H + 1)`-slot recycling shift-register observer for unbounded `□(φ)`
(Algorithm 2, `alg:shift`, `main.tex:778–790`). -/
@[ext] structure UnboundedAlwaysState {Atom : Type u} (φ : SSTLFormula Atom) where
  /-- Current tick counter. -/
  tick : ℕ
  /-- Latched violation bit: `true` once any completed inner copy has failed. -/
  violated : Bool
  /-- `(H + 1)`-slot shift register: slot `k` holds the state of the copy started `k` ticks ago. -/
  slots : Fin (φ.horizon + 1) → SynthState φ

/-- Executable `(H + 1)`-slot recycling shift-register `MealyMachine` for unbounded outer `□(φ)`
over any bounded SSTL inner formula `φ` (Algorithm 2, `alg:shift`). -/
def unboundedAlwaysMealy {Atom : Type u} (φ : SSTLFormula Atom) :
    MealyMachine (UnboundedAlwaysState φ) (Atom → Bool) VerdictPair where
  init :=
    let M := synthMealy φ 0
    ⟨0, false, fun _ ↦ M.init⟩
  step q x :=
    let M := synthMealy φ 0
    let lastRes := M.step (q.slots ⟨φ.horizon, Nat.lt_succ_self _⟩) x
    let violated' := q.violated || (decide (φ.horizon ≤ q.tick) && lastRes.2.neg)
    let slots' : Fin (φ.horizon + 1) → SynthState φ := fun k ↦
      match h : k.val with
      | 0 => M.init
      | m + 1 => (M.step (q.slots ⟨m, by have := k.isLt; omega⟩) x).1
    (⟨q.tick + 1, violated', slots'⟩, ⟨false, violated'⟩)

/-- Shift-register slot invariant for `unboundedAlwaysMealy` (Algorithm 2): before tick `t`,
every active slot `k ≤ t` holds the exact state of `synthMealy φ 0` run from start tick `t - k`,
and `violated` tracks whether any copy completed before tick `t` failed. -/
theorem unboundedAlwaysMealy_stateAt_invariant {Atom : Type u} {φ : SSTLFormula Atom}
    (hφ : φ.WellFormed) (s : ωSequence (Atom → Bool)) (t : ℕ) :
    let q := (unboundedAlwaysMealy φ).stateAt s t
    q.tick = t ∧
    (q.violated = true ↔ ∃ s₀, s₀ + φ.horizon < t ∧ ¬ sstlSat s s₀ φ) ∧
    (∀ k : Fin (φ.horizon + 1), k.val ≤ t →
      q.slots k = (synthMealy φ 0).stateAt (s.drop (t - k.val)) k.val) := by
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · rw [MealyMachine.stateAt_zero]; rfl
    · rw [MealyMachine.stateAt_zero]
      simp [unboundedAlwaysMealy]
    · intro k hk
      have hk0 : k.val = 0 := Nat.eq_zero_of_le_zero hk
      rw [MealyMachine.stateAt_zero, hk0, MealyMachine.stateAt_zero]
      rfl
  | succ t ih =>
    obtain ⟨htick, hviol, hslots⟩ := ih
    rw [MealyMachine.stateAt_succ]
    refine ⟨?_, ?_, ?_⟩
    · change ((unboundedAlwaysMealy φ).stateAt s t).tick + 1 = t + 1
      omega
    · change (((unboundedAlwaysMealy φ).stateAt s t).violated ||
        (decide (φ.horizon ≤ ((unboundedAlwaysMealy φ).stateAt s t).tick) &&
          ((synthMealy φ 0).step (((unboundedAlwaysMealy φ).stateAt s t).slots
            ⟨φ.horizon, Nat.lt_succ_self _⟩) (s t)).2.neg)) = true ↔ _
      rw [htick, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hviol]
      constructor
      · rintro (⟨s₀, hlt, hnot⟩ | ⟨hge, hneg⟩)
        · exact ⟨s₀, Nat.lt_succ_of_lt hlt, hnot⟩
        · have hsl := hslots ⟨φ.horizon, Nat.lt_succ_self _⟩ hge
          rw [hsl] at hneg
          have hst : s t = (s.drop (t - φ.horizon)) φ.horizon := by
            rw [ωSequence.get_drop]
            congr 1
            omega
          rw [hst, ← MealyMachine.outputAt_eq, synthMealy_sound_and_complete hφ,
            explicitPair_eq_ofBool_of_horizon_le _ 0 φ.horizon φ (by omega),
            VerdictPair.neg_ofBool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            sstlSatBool_eq_true_iff, sstlSat_drop_iff, add_zero] at hneg
          exact ⟨t - φ.horizon, by omega, hneg⟩
      · rintro ⟨s₀, hlt, hnot⟩
        by_cases hlt' : s₀ + φ.horizon < t
        · exact Or.inl ⟨s₀, hlt', hnot⟩
        · right
          have heq : s₀ + φ.horizon = t := by omega
          have hge : φ.horizon ≤ t := by omega
          refine ⟨hge, ?_⟩
          have hsl := hslots ⟨φ.horizon, Nat.lt_succ_self _⟩ hge
          rw [hsl]
          have hst : s t = (s.drop (t - φ.horizon)) φ.horizon := by
            rw [ωSequence.get_drop]
            congr 1
            omega
          rw [hst, ← MealyMachine.outputAt_eq, synthMealy_sound_and_complete hφ,
            explicitPair_eq_ofBool_of_horizon_le _ 0 φ.horizon φ (by omega),
            VerdictPair.neg_ofBool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            sstlSatBool_eq_true_iff, sstlSat_drop_iff, add_zero]
          have hs₀ : t - φ.horizon = s₀ := by omega
          rwa [hs₀]
    · intro k hk
      rcases k with ⟨kv, hkl⟩
      cases kv with
      | zero =>
        rw [MealyMachine.stateAt_zero]
        rfl
      | succ m =>
        simp only at hk
        have hmle : m ≤ t := by omega
        have hsl := hslots ⟨m, by omega⟩ hmle
        have hsub : t + 1 - (m + 1) = t - m := by omega
        have hst : s t = (s.drop (t - m)) m := by
          rw [ωSequence.get_drop]
          congr 1
          omega
        change ((synthMealy φ 0).step
          (((unboundedAlwaysMealy φ).stateAt s t).slots ⟨m, by omega⟩) (s t)).1 =
          (synthMealy φ 0).stateAt (s.drop (t + 1 - (m + 1))) (m + 1)
        rw [hsl, hsub, hst, ← MealyMachine.stateAt_succ]

/-- **Unbounded `□` Shift-Register Correctness (Section 5 & Algorithm 2, `alg:shift`)**:
for every well-formed bounded inner SSTL formula `φ`, infinite trace `s`, and tick `t`:
1. `pos = false` at every tick (an unbounded `□` can never be confirmed true on a finite prefix,
   `main.tex:792`),
2. `neg = true` iff some inner copy started at `s₀` with `s₀ + φ.horizon ≤ t` violated `φ`,
3. the verdict satisfies Kleene mutual exclusion (`Valid`), monotonicity (`InfoLE`), and soundness
   for unbounded `□(φ)`: `neg = true → ¬ ∀ s₀, sstlSat s s₀ φ`. -/
theorem unboundedAlwaysMealy_correct {Atom : Type u} {φ : SSTLFormula Atom}
    (hφ : φ.WellFormed) (s : ωSequence (Atom → Bool)) (t : ℕ) :
    ((unboundedAlwaysMealy φ).outputAt s t).pos = false ∧
    (((unboundedAlwaysMealy φ).outputAt s t).neg = true ↔
      ∃ s₀, s₀ + φ.horizon ≤ t ∧ ¬ sstlSat s s₀ φ) ∧
    ((unboundedAlwaysMealy φ).outputAt s t).Valid := by
  have hneg : ((unboundedAlwaysMealy φ).outputAt s t).neg = true ↔
      ∃ s₀, s₀ + φ.horizon ≤ t ∧ ¬ sstlSat s s₀ φ := by
    have hsucc := (unboundedAlwaysMealy_stateAt_invariant hφ s (t + 1)).2.1
    have hsame : ((unboundedAlwaysMealy φ).outputAt s t).neg =
        ((unboundedAlwaysMealy φ).stateAt s (t + 1)).violated := by
      rw [MealyMachine.outputAt_eq, MealyMachine.stateAt_succ]
      rfl
    rw [hsame, hsucc]
    constructor
    · rintro ⟨s₀, hlt, hnot⟩; exact ⟨s₀, by omega, hnot⟩
    · rintro ⟨s₀, hle, hnot⟩; exact ⟨s₀, by omega, hnot⟩
  have hpos : ((unboundedAlwaysMealy φ).outputAt s t).pos = false := by
    rw [MealyMachine.outputAt_eq]
    rfl
  refine ⟨hpos, hneg, ?_⟩
  rw [VerdictPair.valid_iff, hpos]
  rfl

/-- Soundness and monotonicity of `unboundedAlwaysMealy`: once falsified it stays falsified
forever, and any emitted `def_false` refutes `∀ s₀, sstlSat s s₀ φ`. -/
theorem unboundedAlwaysMealy_mono_and_sound {Atom : Type u} {φ : SSTLFormula Atom}
    (hφ : φ.WellFormed) (s : ωSequence (Atom → Bool)) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    Kleene.Value.InfoLE ((unboundedAlwaysMealy φ).outputAt s t₁).toKleene
      ((unboundedAlwaysMealy φ).outputAt s t₂).toKleene ∧
    (((unboundedAlwaysMealy φ).outputAt s t₁).neg = true → ¬ ∀ s₀, sstlSat s s₀ φ) := by
  obtain ⟨hp₁, hn₁, hv₁⟩ := unboundedAlwaysMealy_correct hφ s t₁
  obtain ⟨_, hn₂, hv₂⟩ := unboundedAlwaysMealy_correct hφ s t₂
  refine ⟨?_, ?_⟩
  · rw [VerdictPair.toKleene_infoLE_iff hv₁ hv₂]
    refine ⟨fun hp ↦ absurd hp (by rw [hp₁]; decide), fun hn ↦ ?_⟩
    obtain ⟨s₀, hle, hnot⟩ := hn₁.mp hn
    exact hn₂.mpr ⟨s₀, le_trans hle ht, hnot⟩
  · intro hn hall
    obtain ⟨s₀, _, hnot⟩ := hn₁.mp hn
    exact hnot (hall s₀)

end Papers.arxiv_2608_12693
