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

public import Papers.arxiv_1910_09072.DomainNBA
public import Papers.arxiv_1910_09072.BuchiComplement

import Papers.arxiv_1910_09072.BuchiMuller

/-!
# Type-Checking Automata and Exact Lasso Characterizations

This module defines the type-checking decision problem (`TypeCheckingInstance`,
`TypeCheckingProblem`) for concrete ω-NBTs and deterministic Muller automata (`main.tex:914-975`),
together with exact finite-lasso characterizations of both failure modes:

1. **Half 1 (`HasDomainFailureLasso`)**: `¬ (M₁.lang ⊆ relDom T.rel)` iff the product of `M₁` with
   the Kupferman–Vardi odd-ranking complement `kvCompl (domainNBA T)` has a finite lasso whose
   cycle visits an exact accepting set of `M₁` and hits `kvAccept`.
2. **Half 2 (`HasImageFailureLasso`)**: `¬ (relImage T.rel M₁.lang ⊆ M₂.lang)` iff the repaired
   summary-map transition system — tracking BOTH ending states and intermediate visited states of
   `M₂` for each SST variable (`DMASum`, repairing `main.tex:956-970`) — has a finite lasso whose
   cycle visits an accepting set of `M₁`, visits `T.accept`, appends nonempty output, and whose
   exact set of visited `M₂` states is NOT in `M₂.accSets`.

Both lasso state spaces have bitwidth polynomial in the input size, allowing `TypeChecking.lean` to
apply Savitch's algorithm (`Cslib.Reachability.exists_polyBounded_space_savitch`) directly to prove
**Theorem 2 (`thm:typecheck`)**: `TypeCheckingProblem ∈ PSPACE`.

## Main definitions
- `Papers.arxiv_1910_09072.TypeCheckingInstance`, `TypeCheckingProblem`: concrete input and
  language for the ω-NSST type-checking problem.
- `Papers.arxiv_1910_09072.DMASum`, `dmaSumNil`, `dmaSumChar`, `dmaSumComp`, `evalDMASum`:
  repaired variable summary maps recording both destination state and intermediate visited states
  in `M₂`.
- `Papers.arxiv_1910_09072.HasDomainFailureLasso`, `HasImageFailureLasso`: exact finite-lasso
  characterizations of the two type-checking failure conditions.

## Main results
- `Papers.arxiv_1910_09072.hasDomainFailureLasso_iff`:
  `HasDomainFailureLasso inst ↔ ¬ (inst.M₁.lang ⊆ relDom inst.T.rel)`.
- `Papers.arxiv_1910_09072.hasImageFailureLasso_iff`:
  `HasImageFailureLasso inst ↔ ¬ (relImage inst.T.rel inst.M₁.lang ⊆ inst.M₂.lang)`.
- `Papers.arxiv_1910_09072.mem_typeCheckingProblem_iff`:
  `inst ∈ TypeCheckingProblem ↔ ¬ HasDomainFailureLasso inst ∧ ¬ HasImageFailureLasso inst`.
-/

namespace Papers.arxiv_1910_09072

open Cslib Filter

public section

/-- Concrete input instance to the ω-NSST type-checking problem (`main.tex:914-930`):
input/output alphabet sizes `inAlpha, outAlpha`, deterministic Muller automata `M₁, M₂`, and
nondeterministic streaming ω-string transducer `T`. -/
structure TypeCheckingInstance where
  /-- Input alphabet size `|A|`. -/
  inAlpha : ℕ
  /-- Output alphabet size `|B|`. -/
  outAlpha : ℕ
  /-- Input ω-regular language `L₁` as a deterministic Muller automaton. -/
  M₁ : FinDMA inAlpha
  /-- Nondeterministic streaming ω-string transducer `T` (with Büchi acceptance). -/
  T : FinNBT inAlpha outAlpha
  /-- Target ω-regular language `L₂` as a deterministic Muller automaton. -/
  M₂ : FinDMA outAlpha

/-- The type-checking problem (`main.tex:914`): `L₁ ⊆ dom(T)` and `⟦T⟧(L₁) ⊆ L₂`. -/
@[expose] def TypeCheckingProblem : Set TypeCheckingInstance :=
  { inst | inst.M₁.lang ⊆ relDom inst.T.rel ∧
      ∀ w' ∈ relImage inst.T.rel inst.M₁.lang, w' ∈ inst.M₂.lang }

/-! ### Repaired DMA Summary Maps (`DMASum`) -/

/-- Repaired variable summary map for a deterministic Muller automaton `M₂` on `s₂` states:
`(endSt, vis)` where `endSt r` is the state reached after reading the variable's content from `r`,
and `vis r q` is `true` iff `q` is visited strictly before the end along that finite run (so
`vis r` is nonempty iff the variable's content is nonempty). -/
abbrev DMASum (s₂ : ℕ) : Type :=
  (Fin s₂ → Fin s₂) × (Fin s₂ → Fin s₂ → Bool)

/-- Summary of the empty word `[]`. -/
@[expose] def dmaSumNil (s₂ : ℕ) : DMASum s₂ :=
  (fun r => r, fun _ _ => false)

/-- Summary of a single-letter word `[c]` in `M₂`. -/
@[expose] def dmaSumChar {b : ℕ} (M₂ : FinDMA b) (c : Fin b) : DMASum M₂.numStates :=
  (fun r => M₂.trans r c, fun r q => decide (q = r))

/-- Sequential composition of two DMA summaries (corresponding to word concatenation). -/
@[expose] def dmaSumComp {s₂ : ℕ} (g₁ g₂ : DMASum s₂) : DMASum s₂ :=
  (fun r => g₂.1 (g₁.1 r), fun r q => g₁.2 r q || g₂.2 (g₁.1 r) q)

/-- Exact summary of a concrete finite word `v : List (Fin b)` in `M₂`. -/
@[expose] def dmaSumOfList {b : ℕ} (M₂ : FinDMA b) : List (Fin b) → DMASum M₂.numStates
  | [] => dmaSumNil M₂.numStates
  | c :: rest => dmaSumComp (dmaSumChar M₂ c) (dmaSumOfList M₂ rest)

/-- Evaluate an SST right-hand side `w : List (Fin x ⊕ Fin b)` under a table of DMA summaries. -/
@[expose] def evalDMASum {x b : ℕ} (M₂ : FinDMA b)
    (tbl : Fin x → DMASum M₂.numStates) : List (Fin x ⊕ Fin b) → DMASum M₂.numStates
  | [] => dmaSumNil M₂.numStates
  | Sum.inl v :: rest => dmaSumComp (tbl v) (evalDMASum M₂ tbl rest)
  | Sum.inr c :: rest => dmaSumComp (dmaSumChar M₂ c) (evalDMASum M₂ tbl rest)

theorem dmaSumNil_fst (s₂ : ℕ) (r : Fin s₂) : (dmaSumNil s₂).1 r = r := rfl

theorem dmaSumNil_snd (s₂ : ℕ) (r q : Fin s₂) : (dmaSumNil s₂).2 r q = false := rfl

theorem dmaSumChar_fst {b : ℕ} (M₂ : FinDMA b) (c : Fin b) (r : Fin M₂.numStates) :
    (dmaSumChar M₂ c).1 r = M₂.trans r c := rfl

theorem dmaSumChar_snd {b : ℕ} (M₂ : FinDMA b) (c : Fin b) (r q : Fin M₂.numStates) :
    (dmaSumChar M₂ c).2 r q = decide (q = r) := rfl

theorem dmaSumComp_fst {s₂ : ℕ} (g₁ g₂ : DMASum s₂) (r : Fin s₂) :
    (dmaSumComp g₁ g₂).1 r = g₂.1 (g₁.1 r) := rfl

theorem dmaSumComp_snd {s₂ : ℕ} (g₁ g₂ : DMASum s₂) (r q : Fin s₂) :
    (dmaSumComp g₁ g₂).2 r q = (g₁.2 r q || g₂.2 (g₁.1 r) q) := rfl

theorem evalDMASum_nil {x b : ℕ} (M₂ : FinDMA b) (tbl : Fin x → DMASum M₂.numStates) :
    evalDMASum M₂ tbl [] = dmaSumNil M₂.numStates := rfl

theorem evalDMASum_cons_inl {x b : ℕ} (M₂ : FinDMA b) (tbl : Fin x → DMASum M₂.numStates)
    (v : Fin x) (rest : List (Fin x ⊕ Fin b)) :
    evalDMASum M₂ tbl (Sum.inl v :: rest) = dmaSumComp (tbl v) (evalDMASum M₂ tbl rest) := rfl

theorem evalDMASum_cons_inr {x b : ℕ} (M₂ : FinDMA b) (tbl : Fin x → DMASum M₂.numStates)
    (c : Fin b) (rest : List (Fin x ⊕ Fin b)) :
    evalDMASum M₂ tbl (Sum.inr c :: rest) =
      dmaSumComp (dmaSumChar M₂ c) (evalDMASum M₂ tbl rest) := rfl

/-- Run a `FinDMA` deterministically from starting state `r` on a finite word `v`. -/
@[expose] def FinDMA.runFrom {b : ℕ} (M₂ : FinDMA b) : Fin M₂.numStates → List (Fin b) →
    Fin M₂.numStates
  | r, [] => r
  | r, c :: rest => M₂.runFrom (M₂.trans r c) rest

private theorem FinDMA.runFrom_append {b : ℕ} (M₂ : FinDMA b) (r : Fin M₂.numStates)
    (v₁ v₂ : List (Fin b)) :
    M₂.runFrom r (v₁ ++ v₂) = M₂.runFrom (M₂.runFrom r v₁) v₂ := by
  induction v₁ generalizing r with
  | nil => rfl
  | cons c rest ih => exact ih (M₂.trans r c)

private theorem FinDMA.run_take {b : ℕ} (M₂ : FinDMA b) (w : ωSequence (Fin b)) :
    ∀ n, M₂.runFrom M₂.init (w.take n) = M₂.run w n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have htake : w.take (n + 1) = w.take n ++ [w n] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        by_cases hi : i < n
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · have heq : i = n := by simp at hi1; omega
          subst heq
          rw [List.getElem_append_right (by simp)]; simp
    rw [htake, FinDMA.runFrom_append, ih, FinDMA.run_succ]; rfl

private theorem dmaSumComp_nil_left {s₂ : ℕ} (g : DMASum s₂) :
    dmaSumComp (dmaSumNil s₂) g = g := by
  ext r <;> rfl

private theorem dmaSumComp_assoc {s₂ : ℕ} (g₁ g₂ g₃ : DMASum s₂) :
    dmaSumComp (dmaSumComp g₁ g₂) g₃ = dmaSumComp g₁ (dmaSumComp g₂ g₃) := by
  apply Prod.ext
  · funext r; rfl
  · funext r q; simp [dmaSumComp, Bool.or_assoc]

private theorem dmaSumOfList_append {b : ℕ} (M₂ : FinDMA b) (v₁ v₂ : List (Fin b)) :
    dmaSumOfList M₂ (v₁ ++ v₂) = dmaSumComp (dmaSumOfList M₂ v₁) (dmaSumOfList M₂ v₂) := by
  induction v₁ with
  | nil => simp [dmaSumOfList, dmaSumComp_nil_left]
  | cons c rest ih => simp [dmaSumOfList, ih, dmaSumComp_assoc]

private theorem evalDMASum_eq_dmaSumOfList {x b : ℕ} (M₂ : FinDMA b)
    (α : Valuation (Fin x) (Fin b)) (w : List (Fin x ⊕ Fin b)) :
    evalDMASum M₂ (fun v => dmaSumOfList M₂ (α v)) w = dmaSumOfList M₂ (α.evalWord w) := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | inl v => simp only [evalDMASum, Valuation.evalWord_cons_inl, dmaSumOfList_append, ih]
    | inr c => simp only [evalDMASum, Valuation.evalWord_cons_inr, dmaSumOfList, ih]

private theorem dmaSumOfList_spec {b : ℕ} (M₂ : FinDMA b) (v : List (Fin b)) :
    (∀ r, (dmaSumOfList M₂ v).1 r = M₂.runFrom r v) ∧
    (∀ r q, (dmaSumOfList M₂ v).2 r q = true ↔
      ∃ i : Fin v.length, M₂.runFrom r (v.take i.val) = q) := by
  induction v with
  | nil =>
    refine ⟨fun _ => rfl, fun r q => ?_⟩
    simp [dmaSumOfList, dmaSumNil]
  | cons c rest ih =>
    refine ⟨fun r => ?_, fun r q => ?_⟩
    · simp only [dmaSumOfList, dmaSumComp, dmaSumChar, ih.1]; rfl
    · simp only [dmaSumOfList, dmaSumComp, dmaSumChar, Bool.or_eq_true, decide_eq_true_eq, ih.2]
      constructor
      · rintro (rfl | ⟨i, hi⟩)
        · exact ⟨⟨0, by simp⟩, rfl⟩
        · exact ⟨⟨i.val + 1, by simp⟩, hi⟩
      · rintro ⟨⟨v, hv⟩, h⟩
        cases v with
        | zero => exact Or.inl h.symm
        | succ j => exact Or.inr ⟨⟨j, by simp at hv; omega⟩, h⟩

private theorem dmaSumOfList_vis_nonempty_iff {b : ℕ} (M₂ : FinDMA b) (v : List (Fin b))
    (r : Fin M₂.numStates) :
    (∃ q, (dmaSumOfList M₂ v).2 r q = true) ↔ 0 < v.length := by
  simp only [(dmaSumOfList_spec M₂ v).2]
  constructor
  · rintro ⟨_, i, _⟩; exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  · intro hpos; exact ⟨r, ⟨0, hpos⟩, rfl⟩

/-! ### Helper: Exact Set Equality Test for Muller Acceptance Sets -/

/-- Check whether characteristic bitvector `seen : Fin s → Bool` matches some accepting set in
`M.accSets`. -/
@[expose] def matchesAccSet {a : ℕ} (M : FinDMA a) (seen : Fin M.numStates → Bool) : Bool :=
  M.accSets.any fun F => (List.finRange M.numStates).all fun r => seen r == decide (r ∈ F)

theorem matchesAccSet_eq_any {a : ℕ} (M : FinDMA a) (seen : Fin M.numStates → Bool) :
    matchesAccSet M seen =
      M.accSets.any fun F =>
        (List.finRange M.numStates).all fun r => seen r == decide (r ∈ F) := rfl

theorem matchesAccSet_eq_true_iff {a : ℕ} (M : FinDMA a) (seen : Fin M.numStates → Bool) :
    matchesAccSet M seen = true ↔
      ∃ F ∈ M.accSets, ∀ r, seen r = true ↔ r ∈ F := by
  simp only [matchesAccSet, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq]
  constructor
  · rintro ⟨F, hF, hall⟩
    exact ⟨F, hF, fun r => by rw [hall r]; simp⟩
  · rintro ⟨F, hF, hall⟩
    refine ⟨F, hF, fun r => Bool.eq_iff_iff.mpr ?_⟩
    simpa using hall r

/-! ### Half 1: Exact Lasso Characterization of `¬ (M₁.lang ⊆ relDom T.rel)` -/

/-- State space of Half 1: `(q₁, stKV)` where `q₁ : Fin M₁.numStates` tracks `M₁` and
`stKV : KVState (domainNumStates T)` tracks the Kupferman–Vardi complement of `domainNBA T`. -/
abbrev Half1State (inst : TypeCheckingInstance) : Type :=
  Fin inst.M₁.numStates × KVState (domainNumStates inst.T)

/-- One-step transition relation of the Half 1 product automaton on `c : Fin inst.inAlpha`. -/
@[expose] def half1Step (inst : TypeCheckingInstance) (u : Half1State inst)
    (c : Fin inst.inAlpha) (v : Half1State inst) : Bool :=
  decide (v.1 = inst.M₁.trans u.1 c) && kvStep (domainNBA inst.T) u.2 c v.2

theorem half1Step_eq_and (inst : TypeCheckingInstance) (u : Half1State inst)
    (c : Fin inst.inAlpha) (v : Half1State inst) :
    half1Step inst u c v =
      (decide (v.1 = inst.M₁.trans u.1 c) && kvStep (domainNBA inst.T) u.2 c v.2) := rfl

/-- Exact finite-lasso witness for Half 1 (`M₁.lang ⊈ relDom T.rel`):
a stem from an initial state to a loop anchor `anchor` with `kvAccept anchor = true`, followed by
a nonempty cycle from `anchor` back to `anchor` whose visited `M₁`-states match an accepting set of
`M₁`. -/
@[expose] def HasDomainFailureLasso (inst : TypeCheckingInstance) : Prop :=
  ∃ (anchor : Half1State inst)
    (u₁ : List (Fin inst.inAlpha)) (ρ₁ : Fin (u₁.length + 1) → Half1State inst)
    (u₂ : List (Fin inst.inAlpha)) (ρ₂ : Fin (u₂.length + 1) → Half1State inst),
    (ρ₁ 0).1 = inst.M₁.init ∧
    kvInit (domainNBA inst.T) (ρ₁ 0).2 = true ∧
    ρ₁ (Fin.last u₁.length) = anchor ∧
    (∀ i : Fin u₁.length, half1Step inst (ρ₁ i.castSucc) u₁[i] (ρ₁ i.succ) = true) ∧
    kvAccept (domainNBA inst.T) anchor.2 = true ∧
    0 < u₂.length ∧
    ρ₂ 0 = anchor ∧
    ρ₂ (Fin.last u₂.length) = anchor ∧
    (∀ i : Fin u₂.length, half1Step inst (ρ₂ i.castSucc) u₂[i] (ρ₂ i.succ) = true) ∧
    matchesAccSet inst.M₁
      (fun r => (List.finRange u₂.length).any fun i => decide ((ρ₂ i.castSucc).1 = r)) = true

/-- Exact equivalence between Half 1 lasso existence and domain inclusion failure. -/
theorem hasDomainFailureLasso_iff (inst : TypeCheckingInstance) :
    HasDomainFailureLasso inst ↔ ¬ (inst.M₁.lang ⊆ relDom inst.T.rel) := by
  classical
  let D := domainNBA inst.T
  have hnot_sub : ¬ (inst.M₁.lang ⊆ relDom inst.T.rel) ↔
      ∃ w, inst.M₁.Accepts w ∧ (kvCompl D).Accepts w := by
    rw [Set.not_subset]
    constructor
    · rintro ⟨w, hw1, hw2⟩
      have hwc : w ∈ (kvCompl D).lang := by
        rw [kvCompl_lang, Set.mem_compl_iff, domainNBA_lang]; exact hw2
      exact ⟨w, hw1, hwc⟩
    · rintro ⟨w, hw1, hwc⟩
      have hw2 : w ∉ relDom inst.T.rel := by
        have hmem : w ∈ (kvCompl D).lang := hwc
        rw [kvCompl_lang, Set.mem_compl_iff, domainNBA_lang] at hmem
        exact hmem
      exact ⟨w, hw1, hw2⟩
  rw [hnot_sub]
  constructor
  · -- Lasso → counterexample `w = u₁ u₂^ω`
    rintro ⟨anchor, u₁, ρ₁, u₂, ρ₂, h1init, h1kv, h1last, h1step, hanc_acc, hu2_pos,
      h20, h2last, h2step, hmatch⟩
    let w : ωSequence (Fin inst.inAlpha) := ⟨fun n =>
      if h : n < u₁.length then u₁[n]'h
      else u₂[(n - u₁.length) % u₂.length]'(Nat.mod_lt _ hu2_pos)⟩
    let ρ : ωSequence (Half1State inst) := ⟨fun n =>
      if h : n < u₁.length then ρ₁ ⟨n, by omega⟩
      else ρ₂ ⟨(n - u₁.length) % u₂.length,
        by have := Nat.mod_lt (n - u₁.length) hu2_pos; omega⟩⟩
    have hρ0 : ρ 0 = ρ₁ 0 := by
      change (if h : 0 < u₁.length then _ else _) = _
      split_ifs with h
      · rfl
      · have hu1 : u₁.length = 0 := by omega
        have hlast0 : (Fin.last u₁.length : Fin (u₁.length + 1)) = 0 := Fin.ext hu1
        have h0eq : (⟨(0 - u₁.length) % u₂.length,
            by have := Nat.mod_lt (0 - u₁.length) hu2_pos; omega⟩ : Fin (u₂.length + 1)) = 0 :=
          Fin.ext (by simp)
        rw [h0eq, h20, ← h1last, hlast0]
    have hρ_step : ∀ k, half1Step inst (ρ k) (w k) (ρ (k + 1)) = true := by
      intro k
      by_cases h1 : k + 1 < u₁.length
      · have h0 : k < u₁.length := by omega
        have ha : ρ k = ρ₁ ⟨k, by omega⟩ := by simp [ρ, h0]
        have hb : ρ (k + 1) = ρ₁ ⟨k + 1, by omega⟩ := by simp [ρ, h1]
        have hc : w k = u₁[k]'h0 := by simp [w, h0]
        rw [ha, hb, hc]; exact h1step ⟨k, h0⟩
      · by_cases h0 : k < u₁.length
        · have hk : k + 1 = u₁.length := by omega
          have ha : ρ k = ρ₁ ⟨k, by omega⟩ := by simp [ρ, h0]
          have hb : ρ (k + 1) = anchor := by
            change (if h : k + 1 < u₁.length then _ else _) = anchor
            rw [hk]; simp only [lt_irrefl, ↓reduceDIte, Nat.sub_self, Nat.zero_mod]
            exact h20
          have hc : w k = u₁[k]'h0 := by simp [w, h0]
          rw [ha, hb, hc, ← h1last]
          have hsucc : (⟨k, h0⟩ : Fin u₁.length).succ = Fin.last u₁.length := Fin.ext hk
          rw [← hsucc]; exact h1step ⟨k, h0⟩
        · let d := k - u₁.length
          have hd1 : k + 1 - u₁.length = d + 1 := by omega
          let idx : Fin u₂.length := ⟨d % u₂.length, Nat.mod_lt _ hu2_pos⟩
          have ha : ρ k = ρ₂ idx.castSucc := by simp [ρ, h0, idx, d]
          have hc : w k = u₂[idx] := by simp [w, h0, idx, d]
          have hst := h2step idx
          by_cases hwrap : d % u₂.length + 1 = u₂.length
          · have hmod : (d + 1) % u₂.length = 0 := by
              rw [Nat.add_mod]
              by_cases h1c : u₂.length = 1
              · rw [h1c]; omega
              · rw [Nat.mod_eq_of_lt (by omega : 1 < u₂.length), hwrap, Nat.mod_self]
            have hb : ρ (k + 1) = anchor := by
              change (if h : k + 1 < u₁.length then _ else _) = anchor
              simp only [h1, ↓reduceDIte, hd1, hmod]; exact h20
            have hlast_eq : ρ₂ idx.succ = anchor := by
              have hcast : idx.succ = Fin.last u₂.length := Fin.ext hwrap
              rw [hcast]; exact h2last
            rw [ha, hc, hb, ← hlast_eq]; exact hst
          · have hmod : (d + 1) % u₂.length = d % u₂.length + 1 := by
              have hlt : d % u₂.length + 1 < u₂.length := by
                have := Nat.mod_lt d hu2_pos; omega
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < u₂.length), Nat.mod_eq_of_lt hlt]
            have hb : ρ (k + 1) = ρ₂ idx.succ := by
              change (if h : k + 1 < u₁.length then _ else _) = _
              simp only [h1, ↓reduceDIte, hd1, hmod]; congr 1
            rw [ha, hc, hb]; exact hst
    have hM1_eq : ∀ k, (ρ k).1 = inst.M₁.run w k := by
      intro k
      induction k with
      | zero => rw [hρ0, h1init]; rfl
      | succ k ih =>
        have hst := hρ_step k
        simp only [half1Step, Bool.and_eq_true, decide_eq_true_eq] at hst
        rw [hst.1, ih, FinDMA.run_succ]
    refine ⟨w, ?_, ?_⟩
    · rw [matchesAccSet_eq_true_iff] at hmatch
      obtain ⟨F, hF, hF_iff⟩ := hmatch
      refine ⟨F, hF, ?_⟩
      ext r
      rw [mem_infOcc_iff_forall_exists_ge, Set.mem_ofPred_eq, ← hF_iff r]
      simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · intro hinf
        obtain ⟨k, hk, hrk⟩ := hinf u₁.length
        have hnot : ¬ k < u₁.length := by omega
        have hρk : ρ k = ρ₂ ⟨(k - u₁.length) % u₂.length,
            by have := Nat.mod_lt (k - u₁.length) hu2_pos; omega⟩ := by simp [ρ, hnot]
        refine ⟨⟨(k - u₁.length) % u₂.length, Nat.mod_lt _ hu2_pos⟩, ?_⟩
        rw [← hM1_eq k, hρk] at hrk; exact hrk
      · rintro ⟨i, hi⟩ N
        let k := u₁.length + N * u₂.length + i.val
        refine ⟨k, by
          have : N ≤ N * u₂.length := Nat.le_mul_of_pos_right N hu2_pos; omega, ?_⟩
        have hnot : ¬ k < u₁.length := by omega
        have hmod : (k - u₁.length) % u₂.length = i.val := by
          have hsub : k - u₁.length = i.val + u₂.length * N := by
            simp only [k]; rw [Nat.mul_comm]; omega
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
        have hρk : ρ k = ρ₂ i.castSucc := by
          change (if h : k < u₁.length then _ else _) = _
          simp only [hnot, ↓reduceDIte, hmod]; congr 1
        rw [← hM1_eq k, hρk]; exact hi
    · rw [kvCompl_accepts_iff]
      refine ⟨⟨fun k => (ρ k).2⟩, ?_, fun k => ?_, ?_⟩
      · change kvInit D (ρ 0).2 = true; rw [hρ0]; exact h1kv
      · have hst := hρ_step k
        simp only [half1Step, Bool.and_eq_true] at hst
        exact hst.2
      · rw [Filter.frequently_atTop]
        intro N
        let k := u₁.length + N * u₂.length
        refine ⟨k, by have : N ≤ N * u₂.length := Nat.le_mul_of_pos_right N hu2_pos; omega, ?_⟩
        have hnot : ¬ k < u₁.length := by omega
        have hρk : ρ k = anchor := by
          change (if h : k < u₁.length then _ else _) = anchor
          simp only [hnot, ↓reduceDIte, k, Nat.add_sub_cancel_left, Nat.mul_mod_left]
          exact h20
        change kvAccept D (ρ k).2 = true
        rw [hρk]; exact hanc_acc
  · -- Counterexample `w` → finite lasso
    rintro ⟨w, ⟨F, hF, hinfF⟩, hkv⟩
    rw [kvCompl_accepts_iff] at hkv
    obtain ⟨ρK, hK0, hKtr, hKacc⟩ := hkv
    have hN : ∃ N, ∀ k ≥ N, inst.M₁.run w k ∈ F := by
      have hsub : ∀ q ∉ (inst.M₁.run w).infOcc, ∃ Mq, ∀ k ≥ Mq, inst.M₁.run w k ≠ q := by
        intro q hq
        rw [mem_infOcc_iff_forall_exists_ge] at hq
        push Not at hq; exact hq
      let bad := (Finset.univ : Finset (Fin inst.M₁.numStates)).filter
        fun q => q ∉ (inst.M₁.run w).infOcc
      choose bound hbound using fun q : bad => hsub q.1 (Finset.mem_filter.mp q.2).2
      refine ⟨Finset.univ.sup bound + 1, fun k hk => ?_⟩
      have hmem : inst.M₁.run w k ∈ (inst.M₁.run w).infOcc := by
        by_contra hnot
        have hbad : inst.M₁.run w k ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        have hle := Finset.le_sup (f := bound) (Finset.mem_univ ⟨inst.M₁.run w k, hbad⟩)
        exact hbound ⟨inst.M₁.run w k, hbad⟩ k (by omega) rfl
      rwa [hinfF] at hmem
    obtain ⟨N, hN⟩ := hN
    let comb : ωSequence (Half1State inst) := ⟨fun k => (inst.M₁.run w k, ρK k)⟩
    have hfreq : ∃ᶠ k in atTop, comb k ∈ { st : Half1State inst | kvAccept D st.2 = true } := hKacc
    obtain ⟨anchor, hanc_acc, hanc_inf⟩ := ωSequence.frequently_in_finite_type.mp hfreq
    obtain ⟨k₁, hk₁N, hk₁⟩ := exists_ge_of_mem_infOcc hanc_inf N
    -- Find `k₂ > k₁` hitting `anchor` again after visiting every state in `F`.
    have hhitF : ∀ r ∈ F, ∃ m ≥ k₁, inst.M₁.run w m = r := fun r hr => by
      have hinf : r ∈ (inst.M₁.run w).infOcc := by rw [hinfF]; exact hr
      exact exists_ge_of_mem_infOcc hinf k₁
    choose mOf hmOf using fun r : { r : Fin inst.M₁.numStates // r ∈ F } => hhitF r.1 r.2
    let Mmax := max (k₁ + 1) (Finset.univ.sup mOf + 1)
    obtain ⟨k₂, hk₂M, hk₂⟩ := exists_ge_of_mem_infOcc hanc_inf Mmax
    have hk₁_lt_k₂ : k₁ < k₂ := by omega
    let u₁ := w.take k₁
    let ρ₁ : Fin (u₁.length + 1) → Half1State inst := fun i => comb i.val
    let u₂ := (List.range (k₂ - k₁)).map fun j => w (k₁ + j)
    let ρ₂ : Fin (u₂.length + 1) → Half1State inst := fun i => comb (k₁ + i.val)
    refine ⟨anchor, u₁, ρ₁, u₂, ρ₂, rfl, hK0, ?_, fun i => ?_, hanc_acc, by simp [u₂]; omega,
      by simpa [ρ₂] using hk₁, ?_, fun i => ?_, ?_⟩
    · simp only [ρ₁, Fin.val_last, u₁, ωSequence.length_take]; exact hk₁
    · simp only [half1Step, ρ₁, comb, u₁, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by simp [FinDMA.run_succ], by simpa using hKtr i.val⟩
    · simp only [ρ₂, Fin.val_last, u₂, List.length_map, List.length_range]
      have hadd : k₁ + (k₂ - k₁) = k₂ := by omega
      rw [hadd]; exact hk₂
    · simp only [half1Step, ρ₂, comb, u₂, Bool.and_eq_true, decide_eq_true_eq]
      have hadd : k₁ + (i.val + 1) = k₁ + i.val + 1 := by omega
      exact ⟨by simp [hadd, FinDMA.run_succ], by simpa [hadd] using hKtr (k₁ + i.val)⟩
    · rw [matchesAccSet_eq_true_iff]
      refine ⟨F, hF, fun r => ?_⟩
      simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi⟩
        rw [← hi]; exact hN (k₁ + i.val) (by omega)
      · intro hr
        let r' : { r : Fin inst.M₁.numStates // r ∈ F } := ⟨r, hr⟩
        have hm1 : k₁ ≤ mOf r' := (hmOf r').1
        have hm2 : mOf r' < k₂ := by
          have hle := Finset.le_sup (f := mOf) (Finset.mem_univ r'); omega
        refine ⟨⟨mOf r' - k₁, by simp [u₂]; omega⟩, ?_⟩
        change inst.M₁.run w (k₁ + (mOf r' - k₁)) = r
        have hadd : k₁ + (mOf r' - k₁) = mOf r' := by omega
        rw [hadd]; exact (hmOf r').2

/-! ### Half 2: Exact Lasso Characterization of `¬ (relImage T.rel M₁.lang ⊆ M₂.lang)` -/

/-- State space of the repaired Half 2 summary-map automaton (`main.tex:956-970`, repaired to
track intermediate visited states in `M₂`):
`(q₁, p, q₂, tbl)` where `q₁` tracks `M₁`, `p` tracks `T`, `q₂` tracks `M₂` on `T.outVar`, and
`tbl` maps each variable of `T` to its exact `DMASum` in `M₂`. -/
abbrev Half2State (inst : TypeCheckingInstance) : Type :=
  Fin inst.M₁.numStates × Fin inst.T.numStates × Fin inst.M₂.numStates ×
    (Fin inst.T.numVars → DMASum inst.M₂.numStates)

/-- One-step transition of Half 2 witnessed by a specific transition `tr ∈ inst.T.trans`, together
with the `M₂`-states `visStep : Fin inst.M₂.numStates → Bool` visited on the newly appended chunk
of `T.outVar`. -/
@[expose] def Half2StepWith (inst : TypeCheckingInstance) (u : Half2State inst)
    (c : Fin inst.inAlpha) (v : Half2State inst)
    (visStep : Fin inst.M₂.numStates → Bool) : Prop :=
  v.1 = inst.M₁.trans u.1 c ∧
  ∃ uT, (u.2.1, c, uT, v.2.1) ∈ inst.T.trans ∧
    let sTail := evalDMASum inst.M₂ u.2.2.2 (uT inst.T.outVar).tail
    v.2.2.1 = sTail.1 u.2.2.1 ∧
    (∀ y, v.2.2.2 y = evalDMASum inst.M₂ u.2.2.2 (uT y)) ∧
    visStep = sTail.2 u.2.2.1

/-- Exact finite-lasso witness for Half 2 (`relImage T.rel M₁.lang ⊈ M₂.lang`):
a stem from an initial Half 2 state to a loop anchor `anchor`, followed by a nonempty cycle from
`anchor` back to `anchor` whose visited `M₁`-states match `M₁.accSets`, whose `T`-states hit
`T.accept`, whose accumulated `M₂`-states `seen₂` are nonempty (forcing unbounded output growth),
and whose `seen₂` does NOT match any accepting set of `M₂`. -/
@[expose] def HasImageFailureLasso (inst : TypeCheckingInstance) : Prop :=
  ∃ (anchor : Half2State inst)
    (u₁ : List (Fin inst.inAlpha)) (ρ₁ : Fin (u₁.length + 1) → Half2State inst)
    (u₂ : List (Fin inst.inAlpha)) (ρ₂ : Fin (u₂.length + 1) → Half2State inst)
    (vis₂ : Fin u₂.length → Fin inst.M₂.numStates → Bool),
    (ρ₁ 0).1 = inst.M₁.init ∧
    (ρ₁ 0).2.1 ∈ inst.T.init ∧
    (ρ₁ 0).2.2.1 = inst.M₂.init ∧
    (∀ y, (ρ₁ 0).2.2.2 y = dmaSumNil inst.M₂.numStates) ∧
    ρ₁ (Fin.last u₁.length) = anchor ∧
    (∀ i : Fin u₁.length, ∃ vs, Half2StepWith inst (ρ₁ i.castSucc) u₁[i] (ρ₁ i.succ) vs) ∧
    0 < u₂.length ∧
    ρ₂ 0 = anchor ∧
    ρ₂ (Fin.last u₂.length) = anchor ∧
    (∀ i : Fin u₂.length, Half2StepWith inst (ρ₂ i.castSucc) u₂[i] (ρ₂ i.succ) (vis₂ i)) ∧
    matchesAccSet inst.M₁
      (fun r => (List.finRange u₂.length).any fun i => decide ((ρ₂ i.castSucc).1 = r)) = true ∧
    (∃ i : Fin u₂.length, (ρ₂ i.castSucc).2.1 ∈ inst.T.accept) ∧
    (∃ (i : Fin u₂.length) (r : Fin inst.M₂.numStates), vis₂ i r = true) ∧
    matchesAccSet inst.M₂
      (fun r => (List.finRange u₂.length).any fun i => vis₂ i r) = false

/-- Exact equivalence between Half 2 lasso existence and image inclusion failure. -/
theorem hasImageFailureLasso_iff (inst : TypeCheckingInstance) :
    HasImageFailureLasso inst ↔
      ¬ (∀ w' ∈ relImage inst.T.rel inst.M₁.lang, w' ∈ inst.M₂.lang) := by
  classical
  have hnot_img : (¬ ∀ w' ∈ relImage inst.T.rel inst.M₁.lang, w' ∈ inst.M₂.lang) ↔
      ∃ w w', inst.M₁.Accepts w ∧ (w, w') ∈ inst.T.toOmegaNBT.rel ∧ ¬ inst.M₂.Accepts w' := by
    push Not
    constructor
    · rintro ⟨w', ⟨w, hw1, hR⟩, hnot2⟩; exact ⟨w, w', hw1, hR, hnot2⟩
    · rintro ⟨w, w', hw1, hR, hnot2⟩; exact ⟨w', ⟨w, hw1, hR⟩, hnot2⟩
  rw [hnot_img]
  constructor
  · -- Lasso → counterexample `(w, w')`
    rintro ⟨anchor, u₁, ρ₁, u₂, ρ₂, vis₂, h1m1, h1t, h1m2, h1tbl, h1last, h1step,
      hu2_pos, h20, h2last, h2step, hmatch1, ⟨iAccT, hiAccT⟩, ⟨iGrow, rGrow, hGrow⟩, hnotMatch2⟩
    let w : ωSequence (Fin inst.inAlpha) := ⟨fun n =>
      if h : n < u₁.length then u₁[n]'h
      else u₂[(n - u₁.length) % u₂.length]'(Nat.mod_lt _ hu2_pos)⟩
    let ρ : ωSequence (Half2State inst) := ⟨fun n =>
      if h : n < u₁.length then ρ₁ ⟨n, by omega⟩
      else ρ₂ ⟨(n - u₁.length) % u₂.length,
        by have := Nat.mod_lt (n - u₁.length) hu2_pos; omega⟩⟩
    have hρ0 : ρ 0 = ρ₁ 0 := by
      change (if h : 0 < u₁.length then _ else _) = _
      split_ifs with h
      · rfl
      · have hu1 : u₁.length = 0 := by omega
        have hlast0 : (Fin.last u₁.length : Fin (u₁.length + 1)) = 0 := Fin.ext hu1
        have h0eq : (⟨(0 - u₁.length) % u₂.length,
            by have := Nat.mod_lt (0 - u₁.length) hu2_pos; omega⟩ : Fin (u₂.length + 1)) = 0 :=
          Fin.ext (by simp)
        rw [h0eq, h20, ← h1last, hlast0]
    have hstep_all : ∀ k, ∃ vs, Half2StepWith inst (ρ k) (w k) (ρ (k + 1)) vs ∧
        (¬ k < u₁.length → vs = vis₂ ⟨(k - u₁.length) % u₂.length, Nat.mod_lt _ hu2_pos⟩) := by
      intro k
      by_cases h1 : k + 1 < u₁.length
      · have h0 : k < u₁.length := by omega
        obtain ⟨vs, hvs⟩ := h1step ⟨k, h0⟩
        have ha : ρ k = ρ₁ ⟨k, by omega⟩ := by simp [ρ, h0]
        have hb : ρ (k + 1) = ρ₁ ⟨k + 1, by omega⟩ := by simp [ρ, h1]
        have hc : w k = u₁[k]'h0 := by simp [w, h0]
        exact ⟨vs, by rw [ha, hb, hc]; exact hvs, fun h => absurd h0 h⟩
      · by_cases h0 : k < u₁.length
        · have hk : k + 1 = u₁.length := by omega
          obtain ⟨vs, hvs⟩ := h1step ⟨k, h0⟩
          have ha : ρ k = ρ₁ ⟨k, by omega⟩ := by simp [ρ, h0]
          have hb : ρ (k + 1) = anchor := by
            change (if h : k + 1 < u₁.length then _ else _) = anchor
            rw [hk]; simp only [lt_irrefl, ↓reduceDIte, Nat.sub_self, Nat.zero_mod]
            exact h20
          have hc : w k = u₁[k]'h0 := by simp [w, h0]
          have hsucc : (⟨k, h0⟩ : Fin u₁.length).succ = Fin.last u₁.length := Fin.ext hk
          rw [hsucc, h1last] at hvs
          exact ⟨vs, by rw [ha, hb, hc]; exact hvs, fun h => absurd h0 h⟩
        · let d := k - u₁.length
          have hd1 : k + 1 - u₁.length = d + 1 := by omega
          let idx : Fin u₂.length := ⟨d % u₂.length, Nat.mod_lt _ hu2_pos⟩
          have ha : ρ k = ρ₂ idx.castSucc := by simp [ρ, h0, idx, d]
          have hc : w k = u₂[idx] := by simp [w, h0, idx, d]
          have hst := h2step idx
          refine ⟨vis₂ idx, ?_, fun _ => rfl⟩
          by_cases hwrap : d % u₂.length + 1 = u₂.length
          · have hmod : (d + 1) % u₂.length = 0 := by
              rw [Nat.add_mod]
              by_cases h1c : u₂.length = 1
              · rw [h1c]; omega
              · rw [Nat.mod_eq_of_lt (by omega : 1 < u₂.length), hwrap, Nat.mod_self]
            have hb : ρ (k + 1) = anchor := by
              change (if h : k + 1 < u₁.length then _ else _) = anchor
              simp only [h1, ↓reduceDIte, hd1, hmod]; exact h20
            have hlast_eq : ρ₂ idx.succ = anchor := by
              have hcast : idx.succ = Fin.last u₂.length := Fin.ext hwrap
              rw [hcast]; exact h2last
            rw [ha, hc, hb, ← hlast_eq]; exact hst
          · have hmod : (d + 1) % u₂.length = d % u₂.length + 1 := by
              have hlt : d % u₂.length + 1 < u₂.length := by
                have := Nat.mod_lt d hu2_pos; omega
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < u₂.length), Nat.mod_eq_of_lt hlt]
            have hb : ρ (k + 1) = ρ₂ idx.succ := by
              change (if h : k + 1 < u₁.length then _ else _) = _
              simp only [h1, ↓reduceDIte, hd1, hmod]; congr 1
            rw [ha, hc, hb]; exact hst
    choose vs hvs hvs_cyc using hstep_all
    have huT_ex : ∀ k, ∃ uT, ((ρ k).2.1, w k, uT, (ρ (k + 1)).2.1) ∈ inst.T.trans ∧
        (ρ (k + 1)).2.2.1 = (evalDMASum inst.M₂ (ρ k).2.2.2 (uT inst.T.outVar).tail).1 (ρ k).2.2.1 ∧
        (∀ y, (ρ (k + 1)).2.2.2 y = evalDMASum inst.M₂ (ρ k).2.2.2 (uT y)) ∧
        vs k = (evalDMASum inst.M₂ (ρ k).2.2.2 (uT inst.T.outVar).tail).2 (ρ k).2.2.1 :=
      fun k => (hvs k).2
    choose us hus_tr hus_q2 hus_tbl hus_vs using huT_ex
    let ss : ωSequence (Fin inst.T.numStates) := ⟨fun k => (ρ k).2.1⟩
    let usW : ωSequence (VarUpdate (Fin inst.T.numVars) (Fin inst.outAlpha)) := ⟨us⟩
    have hrunT : inst.T.toOmegaNBT.Run w ss usW :=
      ⟨by change (ρ 0).2.1 ∈ inst.T.init; rw [hρ0]; exact h1t, fun k => hus_tr k⟩
    have hM1_eq : ∀ k, (ρ k).1 = inst.M₁.run w k := by
      intro k
      induction k with
      | zero => rw [hρ0, h1m1]; rfl
      | succ k ih => rw [(hvs k).1, ih, FinDMA.run_succ]
    have htbl_eq : ∀ k y, (ρ k).2.2.2 y = dmaSumOfList inst.M₂ (runVal usW k y) := by
      intro k
      induction k with
      | zero => intro y; rw [hρ0]; exact h1tbl y
      | succ k ih =>
        intro y
        rw [hus_tbl k y, runVal_succ, Valuation.apply_var]
        have hfun : (ρ k).2.2.2 = fun v => dmaSumOfList inst.M₂ (runVal usW k v) := funext ih
        rw [hfun]
        exact evalDMASum_eq_dmaSumOfList inst.M₂ (runVal usW k) (us k y)
    let chunk (k : ℕ) : List (Fin inst.outAlpha) :=
      (runVal usW k).evalWord (us k inst.T.outVar).tail
    have hrunVal_succ_out : ∀ k,
        runVal usW (k + 1) inst.T.outVar = runVal usW k inst.T.outVar ++ chunk k := by
      intro k
      obtain ⟨rest, hrest⟩ := inst.T.appendOnly _ (hus_tr k)
      change us k inst.T.outVar = Sum.inl inst.T.outVar :: rest at hrest
      simp [runVal_succ, Valuation.apply_var, hrest, chunk, usW]
    have hsTail_eq : ∀ k,
        evalDMASum inst.M₂ (ρ k).2.2.2 (us k inst.T.outVar).tail =
          dmaSumOfList inst.M₂ (chunk k) := by
      intro k
      have hfun : (ρ k).2.2.2 = fun v => dmaSumOfList inst.M₂ (runVal usW k v) :=
        funext (htbl_eq k)
      rw [hfun]
      exact evalDMASum_eq_dmaSumOfList inst.M₂ (runVal usW k) (us k inst.T.outVar).tail
    have hq2_eq : ∀ k, (ρ k).2.2.1 = inst.M₂.runFrom inst.M₂.init (runVal usW k inst.T.outVar) := by
      intro k
      induction k with
      | zero => rw [hρ0]; exact h1m2
      | succ k ih =>
        rw [hus_q2 k, hsTail_eq k, (dmaSumOfList_spec inst.M₂ (chunk k)).1, ih,
          hrunVal_succ_out k, FinDMA.runFrom_append]
    -- Unbounded output growth from `hGrow` at `iGrow` on every cycle!
    have hunb : ∀ M, ∃ n, M ≤ (runVal usW n inst.T.outVar).length := by
      intro M
      induction M with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ M ih =>
        obtain ⟨n, hn⟩ := ih
        let k := u₁.length + n * u₂.length + iGrow.val
        have hnot : ¬ k < u₁.length := by omega
        have hmod : (k - u₁.length) % u₂.length = iGrow.val := by
          have hsub : k - u₁.length = iGrow.val + u₂.length * n := by
            simp only [k]; rw [Nat.mul_comm]; omega
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt iGrow.isLt]
        have hvs_k : vs k rGrow = true := by
          rw [hvs_cyc k hnot]
          have hidx_eq : (⟨(k - u₁.length) % u₂.length, Nat.mod_lt _ hu2_pos⟩ :
              Fin u₂.length) = iGrow := Fin.ext hmod
          rw [hidx_eq]; exact hGrow
        rw [hus_vs k, hsTail_eq k] at hvs_k
        have hpos : 0 < (chunk k).length :=
          (dmaSumOfList_vis_nonempty_iff inst.M₂ (chunk k) (ρ k).2.2.1).mp ⟨rGrow, hvs_k⟩
        have hnk : n ≤ k := by
          have : n ≤ n * u₂.length := Nat.le_mul_of_pos_right n hu2_pos; omega
        have hmono : (runVal usW n inst.T.outVar).length ≤
            (runVal usW k inst.T.outVar).length := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnk
          rw [hd]
          clear hd hnk
          induction d with
          | zero => exact le_rfl
          | succ d ihd =>
            exact le_trans ihd (inst.T.toOmegaNBT.outputSeq_prefix_succ hrunT (n + d)).length_le
        refine ⟨k + 1, ?_⟩
        rw [hrunVal_succ_out k, List.length_append]; omega
    obtain ⟨w', hconv⟩ :=
      exists_convergesTo_of_prefix_unbounded
        (fun n => inst.T.toOmegaNBT.outputSeq_prefix_succ hrunT n) hunb
    -- Infinitely many visits to `T.accept` via `iAccT`!
    have haccT : ∃ᶠ k in atTop, ss k ∈ inst.T.toOmegaNBT.accept := by
      rw [Filter.frequently_atTop]
      intro N
      let k := u₁.length + N * u₂.length + iAccT.val
      refine ⟨k, by
        have : N ≤ N * u₂.length := Nat.le_mul_of_pos_right N hu2_pos; omega, ?_⟩
      have hnot : ¬ k < u₁.length := by omega
      have hmod : (k - u₁.length) % u₂.length = iAccT.val := by
        have hsub : k - u₁.length = iAccT.val + u₂.length * N := by
          simp only [k]; rw [Nat.mul_comm]; omega
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt iAccT.isLt]
      have hρk : ρ k = ρ₂ iAccT.castSucc := by
        change (if h : k < u₁.length then _ else _) = _
        simp only [hnot, ↓reduceDIte, hmod]; congr 1
      change (ρ k).2.1 ∈ inst.T.accept
      rw [hρk]; exact hiAccT
    obtain ⟨sacc, hsacc, hsacc_inf⟩ := ωSequence.frequently_in_finite_type.mp haccT
    refine ⟨w, w', ?_, ⟨ss, usW, ⟨hrunT, ⟨sacc, hsacc_inf, hsacc⟩⟩, hconv⟩, ?_⟩
    · -- `inst.M₁.Accepts w`
      rw [matchesAccSet_eq_true_iff] at hmatch1
      obtain ⟨F, hF, hF_iff⟩ := hmatch1
      refine ⟨F, hF, ?_⟩
      ext r
      rw [mem_infOcc_iff_forall_exists_ge, Set.mem_ofPred_eq, ← hF_iff r]
      simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · intro hinf
        obtain ⟨k, hk, hrk⟩ := hinf u₁.length
        have hnot : ¬ k < u₁.length := by omega
        have hρk : ρ k = ρ₂ ⟨(k - u₁.length) % u₂.length,
            by have := Nat.mod_lt (k - u₁.length) hu2_pos; omega⟩ := by simp [ρ, hnot]
        refine ⟨⟨(k - u₁.length) % u₂.length, Nat.mod_lt _ hu2_pos⟩, ?_⟩
        rw [← hM1_eq k, hρk] at hrk; exact hrk
      · rintro ⟨i, hi⟩ N
        let k := u₁.length + N * u₂.length + i.val
        refine ⟨k, by
          have : N ≤ N * u₂.length := Nat.le_mul_of_pos_right N hu2_pos; omega, ?_⟩
        have hnot : ¬ k < u₁.length := by omega
        have hmod : (k - u₁.length) % u₂.length = i.val := by
          have hsub : k - u₁.length = i.val + u₂.length * N := by
            simp only [k]; rw [Nat.mul_comm]; omega
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
        have hρk : ρ k = ρ₂ i.castSucc := by
          change (if h : k < u₁.length then _ else _) = _
          simp only [hnot, ↓reduceDIte, hmod]; congr 1
        rw [← hM1_eq k, hρk]; exact hi
    · -- `¬ inst.M₂.Accepts w'`
      let off (k : ℕ) : ℕ := (runVal usW k inst.T.outVar).length
      have hoff_succ : ∀ k, off (k + 1) = off k + (chunk k).length := fun k => by
        simp [off, hrunVal_succ_out k]
      have hoff_mono : ∀ k₁ k₂, k₁ ≤ k₂ → off k₁ ≤ off k₂ := by
        intro k₁ k₂ hle
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        clear hle
        induction d with
        | zero => exact le_rfl
        | succ d ih =>
          have hadd : k₁ + (d + 1) = k₁ + d + 1 := by omega
          rw [hadd]; have := hoff_succ (k₁ + d); omega
      have hM2_chunk : ∀ k (i : Fin (chunk k).length),
          inst.M₂.run w' (off k + i.val) =
            inst.M₂.runFrom (ρ k).2.2.1 ((chunk k).take i.val) := by
        intro k i
        rw [← FinDMA.run_take, hq2_eq k, ← FinDMA.runFrom_append]
        have hp := hconv.1 (k + 1)
        change runVal usW (k + 1) inst.T.outVar = w'.take (off (k + 1)) at hp
        have htake_eq : w'.take (off k + i.val) =
            runVal usW k inst.T.outVar ++ (chunk k).take i.val := by
          have h1 : (w'.take (off (k + 1))).take (off k + i.val) = w'.take (off k + i.val) := by
            refine List.ext_getElem (by simp [hoff_succ k]) fun j hj1 hj2 => ?_
            simp
          rw [← h1, ← hp, hrunVal_succ_out k, List.take_append,
            List.take_of_length_le (by change off k ≤ off k + i.val; omega)]
          simp [off]
        rw [htake_eq]
      have hinf2_eq : ∀ r, r ∈ (inst.M₂.run w').infOcc ↔
          ((List.finRange u₂.length).any fun i => vis₂ i r) = true := by
        intro r
        rw [mem_infOcc_iff_forall_exists_ge]
        simp only [List.any_eq_true, List.mem_finRange, true_and]
        constructor
        · intro hinf
          obtain ⟨p, hp, hrp⟩ := hinf (off u₁.length)
          have hex : ∃ k, p < off (k + 1) := by
            obtain ⟨n, hn⟩ := hunb (p + 1)
            exact ⟨n, by
              have := hoff_succ n; change p < off (n + 1); change p + 1 ≤ off n at hn; omega⟩
          let k := Nat.find hex
          have hk_lt : p < off (k + 1) := Nat.find_spec hex
          have hk_le : off k ≤ p := by
            cases hk : k with
            | zero => simp [off, Valuation.empty_var]
            | succ k' =>
              have hmin := Nat.find_min hex (by omega : k' < k); omega
          have hk_ge : u₁.length ≤ k := by
            by_contra hlt
            have := hoff_mono (k + 1) u₁.length (by omega); omega
          let j : Fin (chunk k).length := ⟨p - off k, by have := hoff_succ k; omega⟩
          have hadd : off k + j.val = p := by simp [j]; omega
          have hrun_j : inst.M₂.runFrom (ρ k).2.2.1 ((chunk k).take j.val) = r := by
            rw [← hM2_chunk k j, hadd, hrp]
          have hvis_k : vs k r = true := by
            rw [hus_vs k, hsTail_eq k, (dmaSumOfList_spec inst.M₂ (chunk k)).2]
            exact ⟨j, hrun_j⟩
          have hnot : ¬ k < u₁.length := by omega
          rw [hvs_cyc k hnot] at hvis_k
          exact ⟨⟨(k - u₁.length) % u₂.length, Nat.mod_lt _ hu2_pos⟩, hvis_k⟩
        · rintro ⟨i, hi⟩ N
          obtain ⟨n, hn⟩ := hunb N
          let k := u₁.length + n * u₂.length + i.val
          have hnot : ¬ k < u₁.length := by omega
          have hmod : (k - u₁.length) % u₂.length = i.val := by
            have hsub : k - u₁.length = i.val + u₂.length * n := by
              simp only [k]; rw [Nat.mul_comm]; omega
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
          have hvis_k : vs k r = true := by
            rw [hvs_cyc k hnot]
            have hidx_eq : (⟨(k - u₁.length) % u₂.length, Nat.mod_lt _ hu2_pos⟩ :
                Fin u₂.length) = i := Fin.ext hmod
            rw [hidx_eq]; exact hi
          rw [hus_vs k, hsTail_eq k, (dmaSumOfList_spec inst.M₂ (chunk k)).2] at hvis_k
          obtain ⟨j, hj⟩ := hvis_k
          have hnk : n ≤ k := by
            have : n ≤ n * u₂.length := Nat.le_mul_of_pos_right n hu2_pos; omega
          have hmono := hoff_mono n k hnk
          refine ⟨off k + j.val, by change N ≤ off n at hn; omega, ?_⟩
          rw [hM2_chunk k j, hj]
      rintro ⟨F, hF, hinfF⟩
      have hmatch2 : matchesAccSet inst.M₂
          (fun r => (List.finRange u₂.length).any fun i => vis₂ i r) = true := by
        rw [matchesAccSet_eq_true_iff]
        refine ⟨F, hF, fun r => ?_⟩
        rw [← hinf2_eq r, hinfF]; rfl
      rw [hmatch2] at hnotMatch2; cases hnotMatch2
  · -- Counterexample `(w, w')` → finite lasso
    rintro ⟨w, w', ⟨F₁, hF₁, hinf1⟩, ⟨ss, us, ⟨hrunT, ⟨sacc, hsacc_inf, hsacc⟩⟩, hconv⟩, hnot2⟩
    let off (k : ℕ) : ℕ := (runVal us k inst.T.outVar).length
    let chunk (k : ℕ) : List (Fin inst.outAlpha) :=
      (runVal us k).evalWord (us k inst.T.outVar).tail
    have hrunVal_succ_out : ∀ k,
        runVal us (k + 1) inst.T.outVar = runVal us k inst.T.outVar ++ chunk k := by
      intro k
      obtain ⟨rest, hrest⟩ := inst.T.appendOnly _ (hrunT.step k)
      change us k inst.T.outVar = Sum.inl inst.T.outVar :: rest at hrest
      simp [runVal_succ, Valuation.apply_var, hrest, chunk]
    have hoff_succ : ∀ k, off (k + 1) = off k + (chunk k).length := fun k => by
      simp [off, hrunVal_succ_out k]
    have hoff_mono : ∀ k₁ k₂, k₁ ≤ k₂ → off k₁ ≤ off k₂ := by
      intro k₁ k₂ hle
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        have hadd : k₁ + (d + 1) = k₁ + d + 1 := by omega
        rw [hadd]; have := hoff_succ (k₁ + d); omega
    have hN1 : ∃ N₁, ∀ k ≥ N₁, inst.M₁.run w k ∈ F₁ := by
      have hsub : ∀ q ∉ (inst.M₁.run w).infOcc, ∃ Mq, ∀ k ≥ Mq, inst.M₁.run w k ≠ q := by
        intro q hq; rw [mem_infOcc_iff_forall_exists_ge] at hq; push Not at hq; exact hq
      let bad := (Finset.univ : Finset (Fin inst.M₁.numStates)).filter
        fun q => q ∉ (inst.M₁.run w).infOcc
      choose bound hbound using fun q : bad => hsub q.1 (Finset.mem_filter.mp q.2).2
      refine ⟨Finset.univ.sup bound + 1, fun k hk => ?_⟩
      have hmem : inst.M₁.run w k ∈ (inst.M₁.run w).infOcc := by
        by_contra hnot
        have hbad : inst.M₁.run w k ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        have hle := Finset.le_sup (f := bound) (Finset.mem_univ ⟨inst.M₁.run w k, hbad⟩)
        exact hbound ⟨inst.M₁.run w k, hbad⟩ k (by omega) rfl
      rwa [hinf1] at hmem
    obtain ⟨N₁, hN₁⟩ := hN1
    have hN2 : ∃ N₂, ∀ p ≥ N₂, inst.M₂.run w' p ∈ (inst.M₂.run w').infOcc := by
      have hsub : ∀ q ∉ (inst.M₂.run w').infOcc, ∃ Mq, ∀ p ≥ Mq, inst.M₂.run w' p ≠ q := by
        intro q hq; rw [mem_infOcc_iff_forall_exists_ge] at hq; push Not at hq; exact hq
      let bad := (Finset.univ : Finset (Fin inst.M₂.numStates)).filter
        fun q => q ∉ (inst.M₂.run w').infOcc
      choose bound hbound using fun q : bad => hsub q.1 (Finset.mem_filter.mp q.2).2
      refine ⟨Finset.univ.sup bound + 1, fun p hp => ?_⟩
      by_contra hnot
      have hbad : inst.M₂.run w' p ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      have hle := Finset.le_sup (f := bound) (Finset.mem_univ ⟨inst.M₂.run w' p, hbad⟩)
      exact hbound ⟨inst.M₂.run w' p, hbad⟩ p (by omega) rfl
    obtain ⟨N₂, hN₂⟩ := hN2
    obtain ⟨N₃, hN₃⟩ := hconv.2 N₂
    let N₀ := max N₁ N₃
    let comb : ωSequence (Half2State inst) := ⟨fun k =>
      (inst.M₁.run w k, ss k, inst.M₂.run w' (off k),
        fun y => dmaSumOfList inst.M₂ (runVal us k y))⟩
    have hcomb_step : ∀ k, Half2StepWith inst (comb k) (w k) (comb (k + 1))
        ((dmaSumOfList inst.M₂ (chunk k)).2 (inst.M₂.run w' (off k))) := by
      intro k
      refine ⟨rfl, us k, hrunT.step k, ?_, ?_, ?_⟩
      · change inst.M₂.run w' (off (k + 1)) =
          (evalDMASum inst.M₂ (fun y => dmaSumOfList inst.M₂ (runVal us k y))
            (us k inst.T.outVar).tail).1 (inst.M₂.run w' (off k))
        rw [evalDMASum_eq_dmaSumOfList inst.M₂ (runVal us k) (us k inst.T.outVar).tail,
          (dmaSumOfList_spec inst.M₂ (chunk k)).1, ← FinDMA.run_take, ← FinDMA.run_take,
          ← FinDMA.runFrom_append]
        have hp1 := hconv.1 k
        have hp2 := hconv.1 (k + 1)
        change runVal us k inst.T.outVar = w'.take (off k) at hp1
        change runVal us (k + 1) inst.T.outVar = w'.take (off (k + 1)) at hp2
        rw [← hp1, ← hp2, hrunVal_succ_out k]
      · intro y
        change dmaSumOfList inst.M₂ (runVal us (k + 1) y) =
          evalDMASum inst.M₂ (fun v => dmaSumOfList inst.M₂ (runVal us k v)) (us k y)
        rw [runVal_succ, Valuation.apply_var]
        exact (evalDMASum_eq_dmaSumOfList inst.M₂ (runVal us k) (us k y)).symm
      · change (dmaSumOfList inst.M₂ (chunk k)).2 (inst.M₂.run w' (off k)) =
          (evalDMASum inst.M₂ (fun v => dmaSumOfList inst.M₂ (runVal us k v))
            (us k inst.T.outVar).tail).2 (inst.M₂.run w' (off k))
        rw [evalDMASum_eq_dmaSumOfList inst.M₂ (runVal us k) (us k inst.T.outVar).tail]
    have hM2_chunk : ∀ k (i : Fin (chunk k).length),
        inst.M₂.run w' (off k + i.val) =
          inst.M₂.runFrom (inst.M₂.run w' (off k)) ((chunk k).take i.val) := by
      intro k i
      rw [← FinDMA.run_take, ← FinDMA.run_take, ← FinDMA.runFrom_append]
      have hp1 := hconv.1 k
      have hp2 := hconv.1 (k + 1)
      change runVal us k inst.T.outVar = w'.take (off k) at hp1
      change runVal us (k + 1) inst.T.outVar = w'.take (off (k + 1)) at hp2
      have htake_eq : w'.take (off k + i.val) = w'.take (off k) ++ (chunk k).take i.val := by
        have h1 : (w'.take (off (k + 1))).take (off k + i.val) = w'.take (off k + i.val) := by
          refine List.ext_getElem (by simp [hoff_succ k]) fun j hj1 hj2 => ?_
          simp
        rw [← h1, ← hp2, hrunVal_succ_out k, List.take_append,
          List.take_of_length_le (by change off k ≤ off k + i.val; omega), hp1]
        simp [off]
      rw [htake_eq]
    have hfreq_univ : ∃ᶠ k in atTop, comb k ∈ (Set.univ : Set (Half2State inst)) :=
      Filter.Frequently.of_forall fun _ => trivial
    obtain ⟨anchor, _, hanc_inf⟩ := ωSequence.frequently_in_finite_type.mp hfreq_univ
    obtain ⟨k₁, hk₁N, hk₁⟩ := exists_ge_of_mem_infOcc hanc_inf N₀
    -- Collect witnesses after `k₁` for: every `r ∈ F₁`, one `T.accept`, and every `r ∈ infOcc(M₂)`.
    have hhit1 : ∀ r ∈ F₁, ∃ m ≥ k₁, inst.M₁.run w m = r := fun r hr =>
      exists_ge_of_mem_infOcc (by rw [hinf1]; exact hr) k₁
    choose m1Of hm1Of using fun r : { r : Fin inst.M₁.numStates // r ∈ F₁ } => hhit1 r.1 r.2
    obtain ⟨kAcc, hkAcc_ge, hkAcc⟩ := exists_ge_of_mem_infOcc hsacc_inf k₁
    have hhit2 : ∀ r ∈ (inst.M₂.run w').infOcc, ∃ p ≥ off k₁, inst.M₂.run w' p = r :=
      fun r hr => exists_ge_of_mem_infOcc hr (off k₁)
    choose p2Of hp2Of using fun r : { r : Fin inst.M₂.numStates // r ∈ (inst.M₂.run w').infOcc } =>
      hhit2 r.1 r.2
    let Pmax := max (off k₁ + 1) (Finset.univ.sup p2Of + 1)
    obtain ⟨kP, hkP⟩ := hconv.2 Pmax
    let Mmax := max (max (k₁ + 1) (kAcc + 1)) (max (Finset.univ.sup m1Of + 1) (kP + 1))
    obtain ⟨k₂, hk₂M, hk₂⟩ := exists_ge_of_mem_infOcc hanc_inf Mmax
    have hk₁_lt_k₂ : k₁ < k₂ := by omega
    let u₁ := w.take k₁
    let ρ₁ : Fin (u₁.length + 1) → Half2State inst := fun i => comb i.val
    let u₂ := (List.range (k₂ - k₁)).map fun j => w (k₁ + j)
    let ρ₂ : Fin (u₂.length + 1) → Half2State inst := fun i => comb (k₁ + i.val)
    let vis₂ : Fin u₂.length → Fin inst.M₂.numStates → Bool := fun i =>
      (dmaSumOfList inst.M₂ (chunk (k₁ + i.val))).2 (inst.M₂.run w' (off (k₁ + i.val)))
    have hvis₂_iff : ∀ r, ((List.finRange u₂.length).any fun i => vis₂ i r) = true ↔
        r ∈ (inst.M₂.run w').infOcc := by
      intro r
      simp only [List.any_eq_true, List.mem_finRange, true_and, vis₂,
        (dmaSumOfList_spec inst.M₂ _).2]
      constructor
      · rintro ⟨i, j, hj⟩
        have hp_eq : inst.M₂.run w' (off (k₁ + i.val) + j.val) = r := by
          rw [hM2_chunk (k₁ + i.val) j, hj]
        rw [← hp_eq]
        have hgeN2 : N₂ ≤ off (k₁ + i.val) + j.val := by
          have := hoff_mono N₃ (k₁ + i.val) (by omega)
          change N₂ ≤ off N₃ at hN₃; omega
        exact hN₂ _ hgeN2
      · intro hr
        let r' : { r : Fin inst.M₂.numStates // r ∈ (inst.M₂.run w').infOcc } := ⟨r, hr⟩
        let p := p2Of r'
        have hp1 : off k₁ ≤ p := (hp2Of r').1
        have hp2 : p < off k₂ := by
          have hle := Finset.le_sup (f := p2Of) (Finset.mem_univ r')
          have hm := hoff_mono kP k₂ (by omega)
          change Pmax ≤ off kP at hkP; omega
        have hex : ∃ k, p < off (k + 1) := ⟨k₂, by have := hoff_succ k₂; omega⟩
        let k := Nat.find hex
        have hk_lt : p < off (k + 1) := Nat.find_spec hex
        have hk_le : off k ≤ p := by
          cases hk : k with
          | zero => simp [off, Valuation.empty_var]
          | succ k' => have hmin := Nat.find_min hex (by omega : k' < k); omega
        have hk_ge1 : k₁ ≤ k := by
          by_contra hlt; have := hoff_mono (k + 1) k₁ (by omega); omega
        have hk_lt2 : k < k₂ := by
          by_contra hge; have := hoff_mono k₂ k (by omega); omega
        refine ⟨⟨k - k₁, by simp [u₂]; omega⟩, ⟨p - off k, ?_⟩, ?_⟩
        · have hadd : k₁ + (k - k₁) = k := by omega
          rw [hadd]; have := hoff_succ k; omega
        · have hadd : k₁ + (k - k₁) = k := by omega
          have haddp : off k + (p - off k) = p := by omega
          have heq_f : ∀ k' (hk' : k' = k)
              (hj : p - off k < (chunk k').length),
              inst.M₂.runFrom (inst.M₂.run w' (off k')) ((chunk k').take (p - off k)) = r := by
            intro k' hk' hj
            subst k'
            rw [← hM2_chunk k ⟨p - off k, hj⟩, haddp]
            exact (hp2Of r').2
          exact heq_f (k₁ + (k - k₁)) hadd (by rw [hadd]; have := hoff_succ k; omega)
    refine ⟨anchor, u₁, ρ₁, u₂, ρ₂, vis₂, rfl, hrunT.start, rfl, fun _ => rfl, ?_, fun i => ?_,
      by simp [u₂]; omega, by simpa [ρ₂] using hk₁, ?_, fun i => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ρ₁, Fin.val_last, u₁, ωSequence.length_take]; exact hk₁
    · exact ⟨_, by simpa [ρ₁, u₁] using hcomb_step i.val⟩
    · simp only [ρ₂, Fin.val_last, u₂, List.length_map, List.length_range]
      have hadd : k₁ + (k₂ - k₁) = k₂ := by omega
      rw [hadd]; exact hk₂
    · simp only [ρ₂, u₂]
      have hadd : k₁ + (i.val + 1) = k₁ + i.val + 1 := by omega
      simpa [hadd] using hcomb_step (k₁ + i.val)
    · rw [matchesAccSet_eq_true_iff]
      refine ⟨F₁, hF₁, fun r => ?_⟩
      simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi⟩; rw [← hi]; exact hN₁ (k₁ + i.val) (by omega)
      · intro hr
        let r' : { r : Fin inst.M₁.numStates // r ∈ F₁ } := ⟨r, hr⟩
        have hm1 : k₁ ≤ m1Of r' := (hm1Of r').1
        have hm2 : m1Of r' < k₂ := by
          have hle := Finset.le_sup (f := m1Of) (Finset.mem_univ r'); omega
        refine ⟨⟨m1Of r' - k₁, by simp [u₂]; omega⟩, ?_⟩
        change inst.M₁.run w (k₁ + (m1Of r' - k₁)) = r
        have hadd : k₁ + (m1Of r' - k₁) = m1Of r' := by omega
        rw [hadd]; exact (hm1Of r').2
    · refine ⟨⟨kAcc - k₁, by simp [u₂]; omega⟩, ?_⟩
      change ss (k₁ + (kAcc - k₁)) ∈ inst.T.accept
      have hadd : k₁ + (kAcc - k₁) = kAcc := by omega
      rw [hadd, hkAcc]; exact hsacc
    · have hfreq2 : ∃ᶠ p in atTop, inst.M₂.run w' p ∈ (Set.univ : Set (Fin inst.M₂.numStates)) :=
        Filter.Frequently.of_forall fun _ => trivial
      obtain ⟨r₀, _, hr₀_inf⟩ := ωSequence.frequently_in_finite_type.mp hfreq2
      have hmem : ((List.finRange u₂.length).any fun i => vis₂ i r₀) = true :=
        (hvis₂_iff r₀).mpr hr₀_inf
      simp only [List.any_eq_true, List.mem_finRange, true_and] at hmem
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, r₀, hi⟩
    · rw [Bool.eq_false_iff, ne_eq, matchesAccSet_eq_true_iff]
      rintro ⟨F, hF, hall⟩
      refine hnot2 ⟨F, hF, ?_⟩
      ext r
      rw [← hvis₂_iff r, hall r]; rfl

/-- Exact characterization of `TypeCheckingProblem` via the two finite-lasso failure modes. -/
theorem mem_typeCheckingProblem_iff (inst : TypeCheckingInstance) :
    inst ∈ TypeCheckingProblem ↔
      ¬ HasDomainFailureLasso inst ∧ ¬ HasImageFailureLasso inst := by
  rw [hasDomainFailureLasso_iff, hasImageFailureLasso_iff, not_not, not_not]
  rfl

end

end Papers.arxiv_1910_09072
