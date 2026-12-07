module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09707.Automata.VardiWolper
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Push

/-!
# Piterman Compact Safra Trees: Definitions and Structural Invariants

Executable Piterman compact Safra tree determinization (`pitInit`, `pitStep`) for finite
nondeterministic Büchi automata (`FinNBA`), together with tree well-formedness (`PitTreeWF`),
preservation under transitions (`pitStep_wf`), node-count bound `T.length ≤ q`
(`pitTreeWF_length_le`), and step-level transition specifications.

## Main definitions

* `Papers.arxiv_2207_09707.ParityAccepts`: min-even parity acceptance condition on `ℕ → ℕ`.
* `Papers.arxiv_2207_09707.PitTree`, `pitInit`, `pitStep`, `pitRun`, `pitPrio`: executable
  Piterman compact Safra tree transition system.
* `Papers.arxiv_2207_09707.PitTreeWF`: structural invariant guaranteeing `T.length ≤ q`.

## Main results

* `Papers.arxiv_2207_09707.not_parityAccepts_iff`: dichotomy for bounded priority sequences.
* `Papers.arxiv_2207_09707.pitInit_wf`, `pitStep_wf`: preservation of `PitTreeWF`.
* `Papers.arxiv_2207_09707.pitTreeWF_length_le`: every well-formed Piterman tree has at most
  `q` nodes.
* `Papers.arxiv_2207_09707.pitStep_fst_getElem_pitNewIdx`, `pitStep_snd_eq`: step-level
  index and priority specifications used to prove determinization correctness.

## References

* N. Piterman, *From Nondeterministic Büchi and Streett Automata to Deterministic Parity
  Automata*, Logical Methods in Computer Science 3(3:5):1–21, 2007.
* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

/-! ### Min-Parity Acceptance Condition -/

/-- Min-even parity condition on an infinite priority sequence `p : ℕ → ℕ`: the minimum priority
occurring infinitely often exists and is even. -/
def ParityAccepts (p : ℕ → ℕ) : Prop :=
  ∃ m : ℕ, m % 2 = 0 ∧ (∀ N, ∃ t ≥ N, p t = m) ∧ (∃ N, ∀ t ≥ N, m ≤ p t)

theorem parityAccepts_iff (p : ℕ → ℕ) :
    ParityAccepts p ↔
      ∃ m : ℕ, m % 2 = 0 ∧ (∀ N, ∃ t ≥ N, p t = m) ∧ (∃ N, ∀ t ≥ N, m ≤ p t) :=
  Iff.rfl

/-- Every bounded priority sequence `p : ℕ → ℕ` has a unique minimum priority occurring infinitely
often. -/
theorem exists_min_inf_prio {p : ℕ → ℕ} {B : ℕ} (hb : ∀ t, p t < B) :
    ∃ m < B, (∀ N, ∃ t ≥ N, p t = m) ∧ (∃ N, ∀ t ≥ N, m ≤ p t) := by
  classical
  have hex : ∃ m, ∀ N, ∃ t ≥ N, p t = m := by
    by_contra hnone
    push Not at hnone
    have hbd : ∀ k : ℕ, ∃ N, ∀ t ≥ N, k ≤ p t := by
      intro k
      induction k with
      | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨N1, hN1⟩ := ih
        obtain ⟨N2, hN2⟩ := hnone k
        refine ⟨max N1 N2, fun t ht => ?_⟩
        have h1 := hN1 t (le_trans (le_max_left _ _) ht)
        have h2 := hN2 t (le_trans (le_max_right _ _) ht)
        omega
    obtain ⟨N, hN⟩ := hbd B
    have hlt := hb N
    have hge := hN N le_rfl
    omega
  let m := Nat.find hex
  have hm_inf : ∀ N, ∃ t ≥ N, p t = m := Nat.find_spec hex
  have hm_lt : m < B := by
    obtain ⟨t, _, ht⟩ := hm_inf 0
    rw [← ht]
    exact hb t
  have hm_ev : ∃ N, ∀ t ≥ N, m ≤ p t := by
    have haux : ∀ k ≤ m, ∃ N, ∀ t ≥ N, k ≤ p t := by
      intro k
      induction k with
      | zero => intro _; exact ⟨0, fun _ _ => Nat.zero_le _⟩
      | succ k ih =>
        intro hkm
        obtain ⟨N1, hN1⟩ := ih (by omega)
        have hnot : ¬ ∀ N, ∃ t ≥ N, p t = k := Nat.find_min hex (by omega)
        push Not at hnot
        obtain ⟨N2, hN2⟩ := hnot
        refine ⟨max N1 N2, fun t ht => ?_⟩
        have h1 := hN1 t (le_trans (le_max_left _ _) ht)
        have h2 := hN2 t (le_trans (le_max_right _ _) ht)
        omega
    exact haux m le_rfl
  exact ⟨m, hm_lt, hm_inf, hm_ev⟩

/-- Two minimum infinitely-often priorities for the same sequence are equal. -/
theorem eq_of_min_inf_prio {p : ℕ → ℕ} {m₁ m₂ : ℕ}
    (h1inf : ∀ N, ∃ t ≥ N, p t = m₁) (h1ev : ∃ N, ∀ t ≥ N, m₁ ≤ p t)
    (h2inf : ∀ N, ∃ t ≥ N, p t = m₂) (h2ev : ∃ N, ∀ t ≥ N, m₂ ≤ p t) : m₁ = m₂ := by
  obtain ⟨N1, hN1⟩ := h1ev; obtain ⟨N2, hN2⟩ := h2ev
  obtain ⟨t1, ht1, hp1⟩ := h1inf N2; obtain ⟨t2, ht2, hp2⟩ := h2inf N1
  have hle1 := hN2 t1 ht1; have hle2 := hN1 t2 ht2; omega

/-- For any bounded priority sequence `p`, `¬ ParityAccepts p` iff the minimum infinitely-often
priority is odd. -/
theorem not_parityAccepts_iff {p : ℕ → ℕ} {B : ℕ} (hb : ∀ t, p t < B) :
    ¬ ParityAccepts p ↔
      ∃ m < B, m % 2 = 1 ∧ (∀ N, ∃ t ≥ N, p t = m) ∧ (∃ N, ∀ t ≥ N, m ≤ p t) := by
  constructor
  · intro hnot
    obtain ⟨m, hlt, hinf, hev⟩ := exists_min_inf_prio hb
    refine ⟨m, hlt, ?_, hinf, hev⟩
    by_contra hne; exact hnot ⟨m, by omega, hinf, hev⟩
  · rintro ⟨m, _, hodd, hinf, hev⟩ ⟨m', heven, hinf', hev'⟩
    have heq := eq_of_min_inf_prio hinf hev hinf' hev'; omega

/-- Shifting a priority sequence by `1` preserves `ParityAccepts`. -/
theorem parityAccepts_shift_iff (p : ℕ → ℕ) (k : ℕ) :
    ParityAccepts (fun t => p (t + k)) ↔ ParityAccepts p := by
  constructor
  · rintro ⟨m, hev, hinf, ⟨N, hN⟩⟩
    refine ⟨m, hev, fun M => ?_, ⟨N + k, fun t ht => ?_⟩⟩
    · obtain ⟨t, ht, hpt⟩ := hinf M
      exact ⟨t + k, by omega, hpt⟩
    · have := hN (t - k) (by omega)
      dsimp only at this
      rwa [Nat.sub_add_cancel (by omega)] at this
  · rintro ⟨m, hev, hinf, ⟨N, hN⟩⟩
    refine ⟨m, hev, fun M => ?_, ⟨N, fun t ht => hN (t + k) (by omega)⟩⟩
    obtain ⟨t, ht, hpt⟩ := hinf (M + k)
    refine ⟨t - k, by omega, ?_⟩
    dsimp only
    rwa [Nat.sub_add_cancel (by omega)]

/-! ### Bit-Vector Set Helpers -/

/-- Empty set represented as `List Bool` of length `q`. -/
@[expose] def emptyBoolSet (q : ℕ) : List Bool :=
  List.replicate q false

/-- Membership test on a `List Bool` state set. -/
@[expose] def memBoolSet (bs : List Bool) (s : ℕ) : Bool :=
  bs.getD s false

theorem memBoolSet_eq (bs : List Bool) (s : ℕ) : memBoolSet bs s = bs.getD s false := by rfl

/-- Non-emptiness test on a `List Bool` state set. -/
@[expose] def nonEmptyBoolSet (bs : List Bool) : Bool :=
  bs.any id

/-- Intersection of two `List Bool` state sets. -/
@[expose] def interBoolSet (a b : List Bool) : List Bool :=
  List.zipWith (· && ·) a b

/-- Difference `a \ b` of two `List Bool` state sets. -/
@[expose] def diffBoolSet (a b : List Bool) : List Bool :=
  List.zipWith (fun x y => x && !y) a b

theorem interBoolSet_length_le (a b : List Bool) : (interBoolSet a b).length ≤ a.length := by
  simp [interBoolSet]

theorem diffBoolSet_length_le (a b : List Bool) : (diffBoolSet a b).length ≤ a.length := by
  simp [diffBoolSet]

theorem memBoolSet_empty (q s : ℕ) : memBoolSet (emptyBoolSet q) s = false := by
  unfold memBoolSet emptyBoolSet; rw [List.getD_eq_getElem?_getD]; by_cases h : s < q <;> simp [h]

theorem nonEmptyBoolSet_iff (bs : List Bool) :
    nonEmptyBoolSet bs = true ↔ ∃ s < bs.length, memBoolSet bs s = true := by
  unfold nonEmptyBoolSet memBoolSet
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hxt⟩
    obtain ⟨s, hs, hget⟩ := List.getElem_of_mem hx
    refine ⟨s, hs, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
    simpa [hget] using hxt
  · rintro ⟨s, hs, htrue⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs] at htrue
    exact ⟨bs[s], List.getElem_mem hs, htrue⟩

theorem memBoolSet_of_ge {bs : List Bool} {s : ℕ} (h : bs.length ≤ s) :
    memBoolSet bs s = false := by
  unfold memBoolSet; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem interBoolSet_length {a b : List Bool} {q : ℕ} (ha : a.length = q) (hb : b.length = q) :
    (interBoolSet a b).length = q := by simp [interBoolSet, ha, hb]

theorem diffBoolSet_length {a b : List Bool} {q : ℕ} (ha : a.length = q) (hb : b.length = q) :
    (diffBoolSet a b).length = q := by simp [diffBoolSet, ha, hb]

theorem memBoolSet_inter {a b : List Bool} {q : ℕ} (ha : a.length = q) (hb : b.length = q)
    (s : ℕ) : memBoolSet (interBoolSet a b) s = (memBoolSet a s && memBoolSet b s) := by
  unfold memBoolSet interBoolSet
  by_cases hs : s < q
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [ha, hb, hs]), List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)]; simp [List.getElem_zipWith]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp [ha, hb]; omega),
      List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; rfl

theorem memBoolSet_diff {a b : List Bool} {q : ℕ} (ha : a.length = q) (hb : b.length = q)
    (s : ℕ) : memBoolSet (diffBoolSet a b) s = (memBoolSet a s && !memBoolSet b s) := by
  unfold memBoolSet diffBoolSet
  by_cases hs : s < q
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [ha, hb, hs]), List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)]; simp [List.getElem_zipWith]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp [ha, hb]; omega),
      List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; rfl

/-- One-step image `δ(S, a)` of a `List Bool` state set under `A : FinNBA α`. -/
@[expose] def nbaImgSet {α : Type*} (A : FinNBA α) (bs : List Bool) (a : α) : List Bool :=
  (List.range A.numStates).map fun s' =>
    if hs' : s' < A.numStates then
      (List.range A.numStates).any fun s =>
        if hs : s < A.numStates then
          memBoolSet bs s && A.step ⟨s, hs⟩ a ⟨s', hs'⟩
        else false
    else false

/-- Accepting state set `F` of `A : FinNBA α` as a `List Bool`. -/
@[expose] def nbaAcceptSet {α : Type*} (A : FinNBA α) : List Bool :=
  (List.range A.numStates).map fun s =>
    if hs : s < A.numStates then A.accept ⟨s, hs⟩ else false

/-- Initial state set `I₀` of `A : FinNBA α` as a `List Bool`. -/
@[expose] def nbaInitSet {α : Type*} (A : FinNBA α) : List Bool :=
  (List.range A.numStates).map fun s =>
    if hs : s < A.numStates then A.init ⟨s, hs⟩ else false

theorem nbaImgSet_length {α : Type*} (A : FinNBA α) (bs : List Bool) (a : α) :
    (nbaImgSet A bs a).length = A.numStates := by simp [nbaImgSet]

theorem nbaAcceptSet_length {α : Type*} (A : FinNBA α) :
    (nbaAcceptSet A).length = A.numStates := by simp [nbaAcceptSet]

theorem nbaInitSet_length {α : Type*} (A : FinNBA α) :
    (nbaInitSet A).length = A.numStates := by simp [nbaInitSet]

theorem memBoolSet_nbaImgSet_iff {α : Type*} (A : FinNBA α) (bs : List Bool) (a : α) (s' : ℕ) :
    memBoolSet (nbaImgSet A bs a) s' = true ↔
      ∃ (hs' : s' < A.numStates) (s : Fin A.numStates),
        memBoolSet bs s.val = true ∧ A.step s a ⟨s', hs'⟩ = true := by
  unfold memBoolSet nbaImgSet
  rw [List.getD_eq_getElem?_getD]
  by_cases hs' : s' < A.numStates
  · rw [List.getElem?_eq_getElem (by simp [hs'])]
    conv_lhs =>
      simp only [Option.getD_some, List.getElem_map, List.getElem_range, hs', ↓reduceDIte,
        List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨s, hs, hstep⟩
      simp only [hs, ↓reduceDIte, Bool.and_eq_true] at hstep
      exact ⟨hs', ⟨s, hs⟩, hstep⟩
    · rintro ⟨_, ⟨s, hs⟩, h1, h2⟩
      exact ⟨s, hs, by simp only [hs, ↓reduceDIte, Bool.and_eq_true]; exact ⟨h1, h2⟩⟩
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.getD_none, Bool.false_eq_true, false_iff]
    rintro ⟨h, _⟩; exact hs' h

theorem memBoolSet_nbaAcceptSet_iff {α : Type*} (A : FinNBA α) (s : ℕ) :
    memBoolSet (nbaAcceptSet A) s = true ↔ ∃ hs : s < A.numStates, A.accept ⟨s, hs⟩ = true := by
  unfold memBoolSet nbaAcceptSet; rw [List.getD_eq_getElem?_getD]
  by_cases hs : s < A.numStates
  · rw [List.getElem?_eq_getElem (by simp [hs])]; simp [hs]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [hs]

theorem memBoolSet_nbaInitSet_iff {α : Type*} (A : FinNBA α) (s : ℕ) :
    memBoolSet (nbaInitSet A) s = true ↔ ∃ hs : s < A.numStates, A.init ⟨s, hs⟩ = true := by
  unfold memBoolSet nbaInitSet; rw [List.getD_eq_getElem?_getD]
  by_cases hs : s < A.numStates
  · rw [List.getElem?_eq_getElem (by simp [hs])]; simp [hs]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [hs]

/-! ### Piterman Compact Safra Trees -/

/-- A Piterman compact Safra tree: list of nodes `(label, parent)` in strictly increasing creation
order (so `parent < idx`, and index `0` is the unique root whenever the tree is nonempty). -/
abbrev PitTree := List (List Bool × Option ℕ)

/-- Initial Piterman tree for `A : FinNBA α`: single root node labeled with `I₀` (or empty tree
if `I₀ = ∅`). -/
@[expose] def pitInit {α : Type*} (A : FinNBA α) : PitTree :=
  let initLbl := nbaInitSet A
  if nonEmptyBoolSet initLbl then [(initLbl, none)] else []

/-- Step 3 of Piterman's transition: top-down parent intersection and older-sibling subtraction. -/
@[expose] def pitMerge (q : ℕ) (branched : PitTree) : PitTree :=
  branched.foldl (fun acc node =>
    let lbl1 :=
      match node.2 with
      | none => node.1
      | some p => interBoolSet node.1 (acc.getD p (emptyBoolSet q, none)).1
    let lbl2 := acc.foldl (fun cur prev =>
      if prev.2 == node.2 then diffBoolSet cur prev.1 else cur) lbl1
    acc ++ [(lbl2, node.2)]) []

/-- Check whether node `j` in `merged` is green (nonempty and covered by its children). -/
@[expose] def pitIsGreen (q : ℕ) (merged : PitTree) (j : ℕ) : Bool :=
  let lbl := (merged.getD j (emptyBoolSet q, none)).1
  nonEmptyBoolSet lbl &&
    (List.range q).all fun s =>
      !memBoolSet lbl s ||
        (List.range merged.length).any fun c =>
          (merged.getD c (emptyBoolSet q, none)).2 == some j &&
            memBoolSet (merged.getD c (emptyBoolSet q, none)).1 s

/-- Compute the `greenAnc` Boolean array of length `merged.length`, where entry `j` is `true` iff
some strict ancestor `a < j` of `j` is green. -/
@[expose] def pitGreenAncs (q : ℕ) (merged : PitTree) : List Bool :=
  (List.range merged.length).foldl (fun acc j =>
    let g :=
      match (merged.getD j (emptyBoolSet q, none)).2 with
      | none => false
      | some p => pitIsGreen q merged p || acc.getD p false
    acc ++ [g]) []

/-- Find the smallest index `j < bound` satisfying `pred j = true`, or return `defaultVal`. -/
@[expose] def findMinNat (bound defaultVal : ℕ) (pred : ℕ → Bool) : ℕ :=
  (List.range bound).foldl (fun acc j => if acc == defaultVal && pred j then j else acc) defaultVal

/-- Piterman intermediate structures exposed for step-by-step proofs. -/
@[expose] def pitBranched {α : Type*} (A : FinNBA α) (T : PitTree) (a : α) : PitTree :=
  let expanded := T.map fun node => (nbaImgSet A node.1 a, node.2)
  let accSet := nbaAcceptSet A
  let spawned := (List.range T.length).map fun i =>
    (interBoolSet (expanded.getD i (emptyBoolSet A.numStates, none)).1 accSet, some i)
  expanded ++ spawned

/-- Piterman merged tree before pruning empty nodes and descendants of green nodes. -/
@[expose] def pitMerged {α : Type*} (A : FinNBA α) (T : PitTree) (a : α) : PitTree :=
  pitMerge A.numStates (pitBranched A T a)

/-- Survival predicate for node `j` in `merged = pitMerged A T a`. -/
@[expose] def pitSurvives (q : ℕ) (merged : PitTree) (greenAncs : List Bool) (j : ℕ) : Bool :=
  nonEmptyBoolSet (merged.getD j (emptyBoolSet q, none)).1 && !(greenAncs.getD j false)

/-- New compacted index of node `j` among surviving nodes `< j`. -/
@[expose] def pitNewIdx (survives : ℕ → Bool) (j : ℕ) : ℕ :=
  ((List.range j).filter survives).length

/-- Piterman one-step transition `(nextTree, emittedPriority)` on tree `T` and input symbol `a`. -/
@[expose] def pitStep {α : Type*} (A : FinNBA α) (T : PitTree) (a : α) : PitTree × ℕ :=
  let q := A.numStates
  let oldLen := T.length
  let merged := pitMerged A T a
  let greenAncs := pitGreenAncs q merged
  let surv := pitSurvives q merged greenAncs
  let minRem := findMinNat oldLen q fun j =>
    !nonEmptyBoolSet (merged.getD j (emptyBoolSet q, none)).1
  let minGrn := findMinNat oldLen q fun j =>
    surv j && pitIsGreen q merged j
  let prio := min (2 * minRem + 1) (2 * minGrn + 2)
  let survIndices := (List.range merged.length).filter surv
  let nextTree := survIndices.map fun j =>
    let node := merged.getD j (emptyBoolSet q, none)
    (node.1, node.2.map (pitNewIdx surv))
  (nextTree, prio)

/-- Deterministic sequence of Piterman trees on an infinite word `w : ℕ → α`. -/
def pitRun {α : Type*} (A : FinNBA α) (w : ℕ → α) : ℕ → PitTree
  | 0 => pitInit A
  | t + 1 => (pitStep A (pitRun A w t) (w t)).1

/-- Deterministic sequence of priorities emitted by Piterman's automaton on `w : ℕ → α`. -/
def pitPrio {α : Type*} (A : FinNBA α) (w : ℕ → α) (t : ℕ) : ℕ :=
  (pitStep A (pitRun A w t) (w t)).2

theorem pitRun_zero {α : Type*} (A : FinNBA α) (w : ℕ → α) : pitRun A w 0 = pitInit A := by rfl
theorem pitRun_succ {α : Type*} (A : FinNBA α) (w : ℕ → α) (t : ℕ) :
    pitRun A w (t + 1) = (pitStep A (pitRun A w t) (w t)).1 := by rfl
theorem pitPrio_eq {α : Type*} (A : FinNBA α) (w : ℕ → α) (t : ℕ) :
    pitPrio A w t = (pitStep A (pitRun A w t) (w t)).2 := by rfl
theorem pitInit_eq {α : Type*} (A : FinNBA α) :
    pitInit A = if nonEmptyBoolSet (nbaInitSet A) then [(nbaInitSet A, none)] else [] := by rfl
theorem pitIsGreen_eq (q : ℕ) (merged : PitTree) (j : ℕ) :
    pitIsGreen q merged j =
      (nonEmptyBoolSet (merged.getD j (emptyBoolSet q, none)).1 &&
        (List.range q).all fun s =>
          !memBoolSet (merged.getD j (emptyBoolSet q, none)).1 s ||
            (List.range merged.length).any fun c =>
              (merged.getD c (emptyBoolSet q, none)).2 == some j &&
                memBoolSet (merged.getD c (emptyBoolSet q, none)).1 s) := by rfl
theorem pitMerged_eq {α : Type*} (A : FinNBA α) (T : PitTree) (a : α) :
    pitMerged A T a = pitMerge A.numStates ((T.map fun node => (nbaImgSet A node.1 a, node.2)) ++
      (List.range T.length).map fun i =>
        (interBoolSet ((T.map fun node => (nbaImgSet A node.1 a, node.2)).getD i
          (emptyBoolSet A.numStates, none)).1 (nbaAcceptSet A), some i)) := by rfl
theorem pitSurvives_eq (q : ℕ) (merged : PitTree) (greenAncs : List Bool) (j : ℕ) :
    pitSurvives q merged greenAncs j =
      (nonEmptyBoolSet (merged.getD j (emptyBoolSet q, none)).1 && !(greenAncs.getD j false)) := by
  rfl
theorem pitNewIdx_eq (survives : ℕ → Bool) (j : ℕ) :
    pitNewIdx survives j = ((List.range j).filter survives).length := by rfl
theorem pitStep_eq {α : Type*} (A : FinNBA α) (T : PitTree) (a : α) :
    pitStep A T a =
      let q := A.numStates; let merged := pitMerged A T a
      let surv := pitSurvives q merged (pitGreenAncs q merged)
      (((List.range merged.length).filter surv).map fun j =>
          let node := merged.getD j (emptyBoolSet q, none)
          (node.1, node.2.map (pitNewIdx surv)),
        min (2 * findMinNat T.length q (fun j =>
              !nonEmptyBoolSet (merged.getD j (emptyBoolSet q, none)).1) + 1)
            (2 * findMinNat T.length q (fun j => surv j && pitIsGreen q merged j) + 2)) := by rfl

/-! ### Helper Lemmas on `findMinNat`, `pitMerge`, `pitGreenAncs`, and `pitNewIdx` -/

theorem findMinNat_le (bound defaultVal : ℕ) (pred : ℕ → Bool) (hbd : bound ≤ defaultVal) :
    findMinNat bound defaultVal pred ≤ defaultVal := by
  unfold findMinNat
  have haux : ∀ (l : List ℕ) (acc : ℕ), acc ≤ defaultVal → (∀ x ∈ l, x < defaultVal) →
      l.foldl (fun a j => if a == defaultVal && pred j then j else a) acc ≤ defaultVal := by
    intro l
    induction l with
    | nil => intro acc h _; exact h
    | cons x l ih =>
      intro acc hacc hl
      simp only [List.foldl_cons]
      apply ih
      · split_ifs
        · exact Nat.le_of_lt (hl x (List.mem_cons_self ..))
        · exact hacc
      · intro y hy; exact hl y (List.mem_cons_of_mem x hy)
  exact haux (List.range bound) defaultVal le_rfl fun x hx =>
    lt_of_lt_of_le (List.mem_range.mp hx) hbd

theorem findMinNat_spec {bound defaultVal : ℕ} {pred : ℕ → Bool} (hbd : bound ≤ defaultVal) :
    (findMinNat bound defaultVal pred = defaultVal ∧ ∀ j < bound, pred j = false) ∨
    (findMinNat bound defaultVal pred < bound ∧
      pred (findMinNat bound defaultVal pred) = true ∧
      ∀ j < findMinNat bound defaultVal pred, pred j = false) := by
  unfold findMinNat
  have haux : ∀ k ≤ bound,
      let r := (List.range k).foldl
        (fun a j => if a == defaultVal && pred j then j else a) defaultVal
      (r = defaultVal ∧ ∀ j < k, pred j = false) ∨
      (r < k ∧ pred r = true ∧ ∀ j < r, pred j = false) := by
    intro k
    induction k with
    | zero => intro _; left; exact ⟨rfl, fun j hj => by omega⟩
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases ih (by omega) with ⟨hr, hall⟩ | ⟨hlt, hpr, hall⟩
      · rw [hr]
        simp only [beq_self_eq_true, Bool.true_and]
        cases hp : pred k
        · left
          refine ⟨by simp, fun j hj => ?_⟩
          by_cases hjk : j = k
          · subst hjk; exact hp
          · exact hall j (by omega)
        · right
          simp only [↓reduceIte]
          exact ⟨Nat.lt_succ_self k, hp, hall⟩
      · have hne : ((List.range k).foldl
            (fun a j => if a == defaultVal && pred j then j else a) defaultVal == defaultVal) =
            false := beq_false_of_ne (by omega)
        rw [hne, Bool.false_and]
        simp only [Bool.false_eq_true, ↓reduceIte]
        right
        exact ⟨Nat.lt_succ_of_lt hlt, hpr, hall⟩
  exact haux bound le_rfl

theorem pitStep_prio_lt {α : Type*} (A : FinNBA α) (T : PitTree) (a : α)
    (hlen : T.length ≤ A.numStates) :
    (pitStep A T a).2 < 2 * A.numStates + 2 := by
  dsimp only [pitStep]
  have h1 := findMinNat_le T.length A.numStates
    (fun j => !nonEmptyBoolSet ((pitMerged A T a).getD j (emptyBoolSet A.numStates, none)).1) hlen
  omega

/-- Structural well-formedness invariant of Piterman compact Safra trees. -/
def PitTreeWF (q : ℕ) (T : PitTree) : Prop :=
  ∀ (j : ℕ) (hj : j < T.length),
    (T[j]).1.length = q ∧
    nonEmptyBoolSet (T[j]).1 = true ∧
    (j = 0 ↔ (T[j]).2 = none) ∧
    (∀ p, (T[j]).2 = some p → p < j ∧
      ∀ s, memBoolSet (T[j]).1 s = true → memBoolSet (T.getD p (emptyBoolSet q, none)).1 s = true) ∧
    (∀ (k : ℕ) (hk : k < j), (T[k]).2 = (T[j]).2 →
      ∀ s, ¬ (memBoolSet (T[k]).1 s = true ∧ memBoolSet (T[j]).1 s = true)) ∧
    (∃ s < q, memBoolSet (T[j]).1 s = true ∧
      ∀ (c : ℕ) (hc : c < T.length), (T[c]).2 = some j → memBoolSet (T[c]).1 s = false)

theorem pitTreeWF_iff (q : ℕ) (T : PitTree) :
    PitTreeWF q T ↔
      ∀ (j : ℕ) (hj : j < T.length),
        (T[j]).1.length = q ∧
        nonEmptyBoolSet (T[j]).1 = true ∧
        (j = 0 ↔ (T[j]).2 = none) ∧
        (∀ p, (T[j]).2 = some p → p < j ∧
          ∀ s, memBoolSet (T[j]).1 s = true →
            memBoolSet (T.getD p (emptyBoolSet q, none)).1 s = true) ∧
        (∀ (k : ℕ) (hk : k < j), (T[k]).2 = (T[j]).2 →
          ∀ s, ¬ (memBoolSet (T[k]).1 s = true ∧ memBoolSet (T[j]).1 s = true)) ∧
        (∃ s < q, memBoolSet (T[j]).1 s = true ∧
          ∀ (c : ℕ) (hc : c < T.length), (T[c]).2 = some j → memBoolSet (T[c]).1 s = false) :=
  Iff.rfl

/-- Ancestor relation on indices of a tree `T`: `u` is a reflexive-transitive ancestor of `v`. -/
def PitAnc (q : ℕ) (T : PitTree) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen fun a b => b < T.length ∧ (T.getD b (emptyBoolSet q, none)).2 = some a

private theorem pitAnc_le {q : ℕ} {T : PitTree} (hwf : PitTreeWF q T) {a b : ℕ}
    (h : PitAnc q T a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨hb, hpar⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb] at hpar
    have hlt := ((hwf _ hb).2.2.2.1 _ hpar).1
    omega

private theorem pitAnc_subset {q : ℕ} {T : PitTree} (hwf : PitTreeWF q T) {a b : ℕ}
    (h : PitAnc q T a b) {s : ℕ} (hs : memBoolSet (T.getD b (emptyBoolSet q, none)).1 s = true) :
    memBoolSet (T.getD a (emptyBoolSet q, none)).1 s = true := by
  induction h with
  | refl => exact hs
  | tail _ hstep ih =>
    rcases hstep with ⟨hb, hpar⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb] at hpar hs
    exact ih (((hwf _ hb).2.2.2.1 _ hpar).2 s hs)

private theorem pitAnc_first_child {q : ℕ} {T : PitTree} (hwf : PitTreeWF q T)
    {p x : ℕ} (hpx : PitAnc q T p x) (hlt : p < x) :
    ∃ (c : ℕ) (hc : c < T.length), (T[c]'hc).2 = some p ∧ PitAnc q T c x := by
  induction hpx with
  | refl => omega
  | @tail y z hpy hyz ihy =>
    rcases hyz with ⟨hz, hparz⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz] at hparz
    by_cases hpy_eq : p = y
    · subst hpy_eq; exact ⟨z, hz, hparz, .refl⟩
    · have hpy_le := pitAnc_le hwf hpy
      obtain ⟨c, hc, hcp, hcy⟩ := ihy (by omega)
      exact ⟨c, hc, hcp, hcy.tail ⟨hz, by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz]; exact hparz⟩⟩

private theorem pitAnc_of_lt_ne {q : ℕ} {T : PitTree} (hwf : PitTreeWF q T)
    {a b : ℕ} (ha : a < T.length) (hb : b < T.length)
    (hs : ∃ s, memBoolSet (T[a]'ha).1 s = true ∧ memBoolSet (T[b]'hb).1 s = true) :
    PitAnc q T a b ∨ PitAnc q T b a := by
  suffices h : ∀ N a b, a + b = N → ∀ (ha : a < T.length) (hb : b < T.length),
      (∃ s, memBoolSet (T[a]'ha).1 s = true ∧ memBoolSet (T[b]'hb).1 s = true) →
      PitAnc q T a b ∨ PitAnc q T b a by
    exact h (a + b) a b rfl ha hb hs
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b hsum ha hb ⟨s, hsa, hsb⟩
    by_cases hab : a = b
    · subst hab; exact Or.inl .refl
    · rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hb0 : b ≠ 0 := by omega
        cases hp : (T[b]'hb).2 with
        | none => exact (hb0 ((hwf b hb).2.2.1.mpr hp)).elim
        | some p =>
          have hpp := (hwf b hb).2.2.2.1 p hp
          have hp_lt : p < T.length := lt_trans hpp.1 hb
          have hsp : memBoolSet (T[p]'hp_lt).1 s = true := by
            have := hpp.2 s hsb
            rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt] at this
          have hstep : PitAnc q T p b :=
            Relation.ReflTransGen.single ⟨hb, by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; exact hp⟩
          rcases ih (a + p) (by omega) a p rfl ha hp_lt ⟨s, hsa, hsp⟩ with hap | hpa
          · exact Or.inl (hap.trans hstep)
          · by_cases hpa_eq : p = a
            · subst hpa_eq; exact Or.inl hstep
            · have hpa_le := pitAnc_le hwf hpa
              obtain ⟨c, hc, hcp, hca⟩ := pitAnc_first_child hwf hpa (by omega)
              have hsc : memBoolSet (T[c]'hc).1 s = true := by
                have := pitAnc_subset hwf hca (by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; exact hsa)
                rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc] at this
              have hc_le_a := pitAnc_le hwf hca
              have hcb : c < b := by omega
              exact ((hwf b hb).2.2.2.2.1 c hcb (hcp.trans hp.symm) s ⟨hsc, hsb⟩).elim
      · have ha0 : a ≠ 0 := by omega
        cases hp : (T[a]'ha).2 with
        | none => exact (ha0 ((hwf a ha).2.2.1.mpr hp)).elim
        | some p =>
          have hpp := (hwf a ha).2.2.2.1 p hp
          have hp_lt : p < T.length := lt_trans hpp.1 ha
          have hsp : memBoolSet (T[p]'hp_lt).1 s = true := by
            have := hpp.2 s hsa
            rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt] at this
          have hstep : PitAnc q T p a :=
            Relation.ReflTransGen.single ⟨ha, by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; exact hp⟩
          rcases ih (p + b) (by omega) p b rfl hp_lt hb ⟨s, hsp, hsb⟩ with hpb | hbp
          · by_cases hpb_eq : p = b
            · subst hpb_eq; exact Or.inr hstep
            · have hpb_le := pitAnc_le hwf hpb
              obtain ⟨c, hc, hcp, hcb⟩ := pitAnc_first_child hwf hpb (by omega)
              have hsc : memBoolSet (T[c]'hc).1 s = true := by
                have := pitAnc_subset hwf hcb (by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; exact hsb)
                rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc] at this
              have hc_le_b := pitAnc_le hwf hcb
              have hca : c < a := by omega
              exact ((hwf a ha).2.2.2.2.1 c hca (hcp.trans hp.symm) s ⟨hsc, hsa⟩).elim
          · exact Or.inr (hbp.trans hstep)

/-- **Node-count bound**: Every well-formed Piterman tree on `q` states has at most `q` nodes. -/
theorem pitTreeWF_length_le {q : ℕ} {T : PitTree} (hwf : PitTreeWF q T) : T.length ≤ q := by
  classical
  let wit : Fin T.length → Fin q := fun j =>
    let h := (hwf j.val j.isLt).2.2.2.2.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hinj : Function.Injective wit := by
    intro i j hij
    by_contra hne
    have hsi := (Classical.choose_spec (hwf i.val i.isLt).2.2.2.2.2).2
    have hsj := (Classical.choose_spec (hwf j.val j.isLt).2.2.2.2.2).2
    have hseq : (wit i).val = (wit j).val := congrArg Fin.val hij
    let s := (wit i).val
    have hmem_i : memBoolSet (T[i.val]).1 s = true := hsi.1
    have hmem_j : memBoolSet (T[j.val]).1 s = true := by simpa [s, hseq] using hsj.1
    rcases pitAnc_of_lt_ne hwf i.isLt j.isLt ⟨s, hmem_i, hmem_j⟩ with hij_anc | hji_anc
    · have hij_lt : i.val < j.val := by
        have hle := pitAnc_le hwf hij_anc
        have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
        omega
      obtain ⟨c, hc, hci, hcj⟩ := pitAnc_first_child hwf hij_anc hij_lt
      have hsc : memBoolSet (T[c]'hc).1 s = true := by
        have := pitAnc_subset hwf hcj (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt]; exact hmem_j)
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc] at this
      have hfalse := hsi.2 c hc hci
      rw [hsc] at hfalse
      cases hfalse
    · have hji_lt : j.val < i.val := by
        have hle := pitAnc_le hwf hji_anc
        have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
        omega
      obtain ⟨c, hc, hcj, hci⟩ := pitAnc_first_child hwf hji_anc hji_lt
      have hsc : memBoolSet (T[c]'hc).1 s = true := by
        have := pitAnc_subset hwf hci (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]; exact hmem_i)
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc] at this
      have hfalse := hsj.2 c hc hcj
      change memBoolSet (T[c]'hc).1 (wit j).val = false at hfalse
      rw [← hseq] at hfalse
      change memBoolSet (T[c]'hc).1 s = false at hfalse
      rw [hsc] at hfalse
      cases hfalse
  have hcard := Fintype.card_le_of_injective wit hinj
  simpa using hcard

/-! ### Preservation of `PitTreeWF` under `pitInit` and `pitStep` -/

theorem pitInit_wf {α : Type*} (A : FinNBA α) : PitTreeWF A.numStates (pitInit A) := by
  dsimp only [pitInit]
  split_ifs with hne
  · intro j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    refine ⟨nbaInitSet_length A, hne, ⟨fun _ => rfl, fun _ => rfl⟩,
      (fun p hp => by cases hp), (fun k hk => by omega), ?_⟩
    obtain ⟨s, hs, hmem⟩ := (nonEmptyBoolSet_iff _).mp hne
    rw [nbaInitSet_length] at hs
    refine ⟨s, hs, hmem, fun c hc hpar => ?_⟩
    have hc0 : c = 0 := by simp at hc; omega
    subst hc0; cases hpar
  · intro j hj; simp at hj

theorem pitMerge_length (q : ℕ) (branched : PitTree) :
    (pitMerge q branched).length = branched.length := by
  unfold pitMerge
  have haux : ∀ (l acc : PitTree),
      (l.foldl (fun acc node =>
        let lbl1 := match node.2 with
          | none => node.1
          | some p => interBoolSet node.1 (acc.getD p (emptyBoolSet q, none)).1
        let lbl2 := acc.foldl (fun cur prev =>
          if prev.2 == node.2 then diffBoolSet cur prev.1 else cur) lbl1
        acc ++ [(lbl2, node.2)]) acc).length = acc.length + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x l ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega
  simpa using haux branched []

/-- Specification of `pitMerge`: length, parents, label lengths, subset of parent, sibling
disjointness, and membership preservation (to self or an older sibling). -/
theorem pitMerge_spec (q : ℕ) (branched : PitTree)
    (hlen : ∀ j (hj : j < branched.length), (branched[j]).1.length = q)
    (hpar_lt : ∀ j (hj : j < branched.length) p, (branched[j]).2 = some p → p < j) :
    let merged := pitMerge q branched
    merged.length = branched.length ∧
    (∀ j (hj : j < merged.length),
      (merged[j]).1.length = q ∧
      (merged[j]).2 = (branched[j]'(by rw [pitMerge_length] at hj; exact hj)).2) ∧
    (∀ j (hj : j < merged.length) s,
      memBoolSet (merged[j]).1 s = true ↔
        memBoolSet (branched[j]'(by rw [pitMerge_length] at hj; exact hj)).1 s = true ∧
        (∀ p, (merged[j]).2 = some p →
          memBoolSet (merged.getD p (emptyBoolSet q, none)).1 s = true) ∧
        (∀ k (hk : k < j), (merged[k]).2 = (merged[j]).2 →
          memBoolSet (merged[k]).1 s = false)) := by
  -- Prove by induction on prefix length of `branched`
  let stepFn : PitTree → (List Bool × Option ℕ) → PitTree := fun acc node =>
    let lbl1 := match node.2 with
      | none => node.1
      | some p => interBoolSet node.1 (acc.getD p (emptyBoolSet q, none)).1
    let lbl2 := acc.foldl (fun cur prev =>
      if prev.2 == node.2 then diffBoolSet cur prev.1 else cur) lbl1
    acc ++ [(lbl2, node.2)]
  have hdiff_fold : ∀ (acc : PitTree) (par : Option ℕ) (lbl : List Bool),
      lbl.length = q → (∀ x ∈ acc, x.1.length = q) →
      (acc.foldl (fun cur prev => if prev.2 == par then diffBoolSet cur prev.1 else cur)
        lbl).length = q ∧
      ∀ s, memBoolSet (acc.foldl (fun cur prev =>
        if prev.2 == par then diffBoolSet cur prev.1 else cur) lbl) s = true ↔
        memBoolSet lbl s = true ∧
        ∀ k (hk : k < acc.length), (acc[k]).2 = par → memBoolSet (acc[k]).1 s = false := by
    intro acc par
    induction acc using List.reverseRecOn with
    | nil =>
      intro lbl hlbl _
      exact ⟨hlbl, fun s => by simp⟩
    | append_singleton acc x ih =>
      intro lbl hlbl hacc
      have hacc' : ∀ y ∈ acc, y.1.length = q := fun y hy => hacc y (List.mem_append_left _ hy)
      have hx : x.1.length = q := hacc x (List.mem_append_right _ (List.mem_singleton_self x))
      obtain ⟨ih_len, ih_mem⟩ := ih lbl hlbl hacc'
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      constructor
      · split_ifs
        · exact diffBoolSet_length ih_len hx
        · exact ih_len
      · intro s
        by_cases hxp : x.2 = par
        · have hbeq : (x.2 == par) = true := beq_iff_eq.mpr hxp
          simp only [hbeq, ↓reduceIte]
          rw [memBoolSet_diff ih_len hx, Bool.and_eq_true, ih_mem s]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨h1, fun k hk hkp => ?_⟩
            by_cases hlt : k < acc.length
            · rw [List.getElem_append_left hlt] at hkp ⊢
              exact h2 k hlt hkp
            · have hk_eq : k = acc.length := by simp at hk; omega
              subst hk_eq
              simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
              cases h : memBoolSet x.1 s <;> simp_all
          · rintro ⟨h1, h2⟩
            refine ⟨⟨h1, fun k hk hkp => ?_⟩, ?_⟩
            · have hk' : k < (acc ++ [x]).length := by simp; omega
              have := h2 k hk' (by rw [List.getElem_append_left hk]; exact hkp)
              rwa [List.getElem_append_left hk] at this
            · have hk' : acc.length < (acc ++ [x]).length := by simp
              have hfx := h2 acc.length hk' (by simp [hxp])
              simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_cons_zero] at hfx
              simp [hfx]
        · have hbeq : (x.2 == par) = false := beq_false_of_ne hxp
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          rw [ih_mem s]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, fun k hk hkp => ?_⟩
            by_cases hlt : k < acc.length
            · rw [List.getElem_append_left hlt] at hkp ⊢
              exact h2 k hlt hkp
            · have hk_eq : k = acc.length := by simp at hk; omega
              subst hk_eq
              simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_cons_zero] at hkp
              exact (hxp hkp).elim
          · rintro ⟨h1, h2⟩
            refine ⟨h1, fun k hk hkp => ?_⟩
            have hk' : k < (acc ++ [x]).length := by simp; omega
            have := h2 k hk' (by rw [List.getElem_append_left hk]; exact hkp)
            rwa [List.getElem_append_left hk] at this
  have hmain : ∀ l : PitTree,
      (∀ j (hj : j < l.length), (l[j]).1.length = q) →
      (∀ j (hj : j < l.length) p, (l[j]).2 = some p → p < j) →
      let m := l.foldl stepFn []
      m.length = l.length ∧
      (∀ j (hj : j < m.length) (hj' : j < l.length),
        (m[j]).1.length = q ∧ (m[j]).2 = (l[j]'hj').2) ∧
      (∀ j (hj : j < m.length) (hj' : j < l.length) s,
        memBoolSet (m[j]).1 s = true ↔
          memBoolSet (l[j]'hj').1 s = true ∧
          (∀ p, (m[j]).2 = some p →
            memBoolSet (m.getD p (emptyBoolSet q, none)).1 s = true) ∧
          (∀ k (hk : k < j), (m[k]'(lt_trans hk hj)).2 = (m[j]).2 →
            memBoolSet (m[k]'(lt_trans hk hj)).1 s = false)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _ _; exact ⟨rfl, fun j hj => by simp at hj, fun j hj => by simp at hj⟩
    | append_singleton l x ih =>
      intro hl_len hl_par
      have hl_len' : ∀ j (hj : j < l.length), (l[j]).1.length = q := fun j hj => by
        have := hl_len j (by simp; omega)
        rwa [List.getElem_append_left hj] at this
      have hl_par' : ∀ j (hj : j < l.length) p, (l[j]).2 = some p → p < j := fun j hj p hp => by
        have := hl_par j (by simp; omega) p (by rw [List.getElem_append_left hj]; exact hp)
        exact this
      have hx_len : x.1.length = q := by
        have := hl_len l.length (by simp)
        simpa using this
      have hx_par : ∀ p, x.2 = some p → p < l.length := fun p hp =>
        hl_par l.length (by simp) p (by simpa using hp)
      obtain ⟨ih_len, ih_meta, ih_mem⟩ := ih hl_len' hl_par'
      set acc := l.foldl stepFn [] with hacc_def
      have hacc_len : ∀ y ∈ acc, y.1.length = q := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
        exact (ih_meta k hk (by omega)).1
      let lbl1 := match x.2 with
        | none => x.1
        | some p => interBoolSet x.1 (acc.getD p (emptyBoolSet q, none)).1
      have hlbl1_len : lbl1.length = q := by
        dsimp only [lbl1]
        cases hp : x.2 with
        | none => exact hx_len
        | some p =>
          have hp_lt : p < acc.length := by rw [ih_len]; exact hx_par p hp
          apply interBoolSet_length hx_len
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt]
          exact (ih_meta p hp_lt (by omega)).1
      obtain ⟨hlbl2_len, hlbl2_mem⟩ := hdiff_fold acc x.2 lbl1 hlbl1_len hacc_len
      have hstep_eq : (l ++ [x]).foldl stepFn [] =
          acc ++ [(acc.foldl (fun cur prev =>
            if prev.2 == x.2 then diffBoolSet cur prev.1 else cur) lbl1, x.2)] := by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep_eq]; simp [ih_len]
      · intro j hj hj'
        revert hj
        rw [hstep_eq]
        intro hj
        by_cases hlt : j < acc.length
        · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
          exact ih_meta j hlt (by omega)
        · have hjeq : j = acc.length := by simp at hj; omega
          subst hjeq
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
          refine ⟨hlbl2_len, ?_⟩
          have hll : acc.length = l.length := ih_len
          rw [List.getElem_append_right (by omega)]
          simp [hll]
      · intro j hj hj' s
        revert hj
        rw [hstep_eq]
        intro hj
        by_cases hlt : j < acc.length
        · have hltl : j < l.length := by omega
          rw [List.getElem_append_left hlt, List.getElem_append_left hltl, ih_mem j hlt hltl s]
          refine and_congr_right fun _ => and_congr ?_ ?_
          · refine forall₂_congr fun p hp => ?_
            have hp_lt : p < j := by
              rw [(ih_meta j hlt hltl).2] at hp
              exact hl_par' j hltl p hp
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (lt_trans hp_lt hlt)]
          · refine forall₂_congr fun k hk => ?_
            rw [List.getElem_append_left (lt_trans hk hlt)]
        · have hjeq : j = acc.length := by simp at hj; omega
          subst hjeq
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
          rw [List.getElem_append_right (by omega)]
          have hsub : acc.length - l.length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
          rw [hlbl2_mem s]
          have hlbl1_iff : memBoolSet lbl1 s = true ↔
              memBoolSet x.1 s = true ∧
              ∀ p, x.2 = some p →
                memBoolSet ((acc ++ [(acc.foldl (fun cur prev =>
                  if prev.2 == x.2 then diffBoolSet cur prev.1 else cur) lbl1, x.2)]).getD
                  p (emptyBoolSet q, none)).1 s = true := by
            dsimp only [lbl1]
            cases hp : x.2 with
            | none => simp
            | some p =>
              have hp_lt : p < acc.length := by rw [ih_len]; exact hx_par p hp
              have hplen : (acc.getD p (emptyBoolSet q, none)).1.length = q := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt]
                exact (ih_meta p hp_lt (by omega)).1
              rw [memBoolSet_inter hx_len hplen, Bool.and_eq_true]
              refine and_congr_right fun _ => ?_
              simp only [Option.some.injEq, forall_eq']
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left hp_lt]
          rw [hlbl1_iff, and_assoc]
          refine and_congr_right fun _ => and_congr_right fun _ => ?_
          refine forall₂_congr fun k hk => ?_
          rw [List.getElem_append_left hk]
  obtain ⟨hl, hm, hmem⟩ := hmain branched hlen hpar_lt
  exact ⟨hl, fun j hj => hm j hj (by rw [pitMerge_length] at hj; exact hj),
    fun j hj s => hmem j hj (by rw [pitMerge_length] at hj; exact hj) s⟩

theorem pitGreenAncs_length (q : ℕ) (merged : PitTree) :
    (pitGreenAncs q merged).length = merged.length := by
  unfold pitGreenAncs
  have haux : ∀ (l : List ℕ) (acc : List Bool),
      (l.foldl (fun acc j =>
        let g := match (merged.getD j (emptyBoolSet q, none)).2 with
          | none => false
          | some p => pitIsGreen q merged p || acc.getD p false
        acc ++ [g]) acc).length = acc.length + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x l ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  simpa using haux (List.range merged.length) []

theorem pitGreenAncs_getD (q : ℕ) (merged : PitTree)
    (hpar : ∀ j (hj : j < merged.length) p, (merged[j]).2 = some p → p < j) :
    ∀ j (hj : j < merged.length),
      (pitGreenAncs q merged).getD j false =
        match (merged[j]).2 with
        | none => false
        | some p => pitIsGreen q merged p || (pitGreenAncs q merged).getD p false := by
  let f : List Bool → ℕ → List Bool := fun acc j =>
    let g := match (merged.getD j (emptyBoolSet q, none)).2 with
      | none => false
      | some p => pitIsGreen q merged p || acc.getD p false
    acc ++ [g]
  have hpref : ∀ k (hk : k ≤ merged.length),
      ((List.range k).foldl f []).length = k ∧
      ∀ j (hj : j < k), ((List.range k).foldl f []).getD j false =
        match (merged[j]'(lt_of_lt_of_le hj hk)).2 with
        | none => false
        | some p => pitIsGreen q merged p || ((List.range k).foldl f []).getD p false := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, fun j hj => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih_len, ih_get⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range k).foldl f []
      have hlen : (f acc k).length = k + 1 := by simp [f, ih_len]
      refine ⟨hlen, fun j hj => ?_⟩
      by_cases hlt : j < k
      · have hgj : (f acc k).getD j false = acc.getD j false := by
          dsimp only [f]
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (show j < acc.length by omega)]
        rw [hgj, ih_get j hlt]
        cases hp : (merged[j]'(lt_of_lt_of_le hj hk)).2 with
        | none => rfl
        | some p =>
          have hplt : p < j := hpar j (lt_of_lt_of_le hj hk) p hp
          have hgp : (f acc k).getD p false = acc.getD p false := by
            dsimp only [f]
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (show p < acc.length by omega)]
          dsimp only
          rw [hgp]
      · have hjeq : j = k := by omega
        subst hjeq
        have hgj : (f acc j).getD j false =
            match (merged.getD j (emptyBoolSet q, none)).2 with
            | none => false
            | some p => pitIsGreen q merged p || acc.getD p false := by
          dsimp only [f]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
          simp [ih_len]
        rw [hgj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        dsimp only [Option.getD_some]
        cases hp : (merged[j]'(lt_of_lt_of_le hj hk)).2 with
        | none => rfl
        | some p =>
          have hplt : p < j := hpar j (lt_of_lt_of_le hj hk) p hp
          have hgp : (f acc j).getD p false = acc.getD p false := by
            dsimp only [f]
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (show p < acc.length by omega)]
          dsimp only
          rw [hgp]
  exact (hpref merged.length le_rfl).2

theorem pitNewIdx_le (surv : ℕ → Bool) (j : ℕ) : pitNewIdx surv j ≤ j := by
  unfold pitNewIdx
  exact (List.length_filter_le _ _).trans (by simp)

private theorem range_split_at {n j : ℕ} (hj : j < n) :
    List.range n = List.range j ++ [j] ++ (List.range (n - j - 1)).map (· + (j + 1)) := by
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 hk2
    rw [List.getElem_range]
    by_cases h1 : k < j
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_range]
    · by_cases h2 : k = j
      · subst h2
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
        simp only [List.length_append, List.length_range, List.length_singleton]
        omega

theorem pitNewIdx_lt_of_lt {surv : ℕ → Bool} {a b : ℕ} (hab : a < b) (ha : surv a = true) :
    pitNewIdx surv a < pitNewIdx surv b := by
  unfold pitNewIdx
  rw [range_split_at hab, List.filter_append, List.filter_append]
  simp only [List.filter_cons, ha, ↓reduceIte, List.filter_nil, List.length_append,
    List.length_singleton]
  omega

theorem pitNewIdx_lt_self_of_not_surv {surv : ℕ → Bool} {e j : ℕ} (hej : e < j)
    (he : surv e = false) : pitNewIdx surv j < j := by
  unfold pitNewIdx
  rw [range_split_at hej, List.filter_append, List.filter_append]
  simp only [List.filter_cons, he, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
    List.length_append, List.length_nil]
  have h1 := List.length_filter_le surv (List.range e)
  have h2 := List.length_filter_le surv ((List.range (j - e - 1)).map (· + (e + 1)))
  simp only [List.length_range, List.length_map] at h1 h2
  omega

theorem pitNewIdx_eq_self_of_all_surv {surv : ℕ → Bool} {j : ℕ}
    (hall : ∀ k < j, surv k = true) : pitNewIdx surv j = j := by
  unfold pitNewIdx
  have hfilt : (List.range j).filter surv = List.range j :=
    List.filter_eq_self.mpr fun k hk => hall k (List.mem_range.mp hk)
  rw [hfilt, List.length_range]

/-- Correspondence between `(List.range n).filter surv` and `pitNewIdx surv`. -/
theorem filter_range_getElem_pitNewIdx {n : ℕ} {surv : ℕ → Bool} {j : ℕ} (hj : j < n)
    (hs : surv j = true) :
    ∃ hlt : pitNewIdx surv j < ((List.range n).filter surv).length,
      ((List.range n).filter surv)[pitNewIdx surv j]'hlt = j := by
  have hlt : pitNewIdx surv j < ((List.range n).filter surv).length := by
    rw [range_split_at hj, List.filter_append, List.filter_append]
    simp only [List.filter_cons, hs, ↓reduceIte, List.filter_nil, List.length_append,
      List.length_singleton, pitNewIdx]
    omega
  refine ⟨hlt, ?_⟩
  have heq : (List.range n).filter surv =
      (List.range j).filter surv ++ [j] ++
        ((List.range (n - j - 1)).map (· + (j + 1))).filter surv := by
    rw [range_split_at hj, List.filter_append, List.filter_append]
    simp only [List.filter_cons, hs, ↓reduceIte, List.filter_nil]
  have hidx : pitNewIdx surv j = ((List.range j).filter surv).length := rfl
  simp only [heq]
  rw [List.getElem_append_left (by simp [hidx]), List.getElem_append_right (by omega)]
  simp [hidx]

theorem pitNewIdx_getElem_filter_range {n : ℕ} {surv : ℕ → Bool} {i : ℕ}
    (hi : i < ((List.range n).filter surv).length) :
    pitNewIdx surv (((List.range n).filter surv)[i]'hi) = i := by
  let j := ((List.range n).filter surv)[i]'hi
  have hj_mem : j ∈ (List.range n).filter surv := List.getElem_mem hi
  rw [List.mem_filter, List.mem_range] at hj_mem
  obtain ⟨hlt, hget⟩ := filter_range_getElem_pitNewIdx hj_mem.1 hj_mem.2
  have hnodup : ((List.range n).filter surv).Nodup := List.Nodup.filter _ List.nodup_range
  exact (List.Nodup.getElem_inj_iff hnodup).mp hget

/-- **Preservation of `PitTreeWF` under `pitStep`**: if `T` is well-formed on `A.numStates`, then
`(pitStep A T a).1` is also well-formed. -/
theorem pitStep_wf {α : Type*} (A : FinNBA α) {T : PitTree} (hwf : PitTreeWF A.numStates T)
    (a : α) : PitTreeWF A.numStates (pitStep A T a).1 := by
  set q := A.numStates
  set br := pitBranched A T a with hbr_def
  set merged := pitMerged A T a with hmerged_def
  set gAncs := pitGreenAncs q merged with hgAncs_def
  set surv := pitSurvives q merged gAncs with hsurv_def
  have hbr_len : br.length = 2 * T.length := by
    simp [br, pitBranched]; omega
  have hbr_lbl_len : ∀ j (hj : j < br.length), (br[j]).1.length = q := by
    intro j hj
    dsimp only [br, pitBranched] at hj ⊢
    by_cases hlt : j < T.length
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
      exact nbaImgSet_length A _ a
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map]
      simp only [List.length_map, List.getElem_range]
      have hidx : j - T.length < T.length := by simp at hj; omega
      have hexp_len : ((T.map fun node => (nbaImgSet A node.1 a, node.2)).getD
          (j - T.length) (emptyBoolSet q, none)).1.length = q := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidx])]
        simp only [Option.getD_some, List.getElem_map]
        exact nbaImgSet_length A _ a
      exact interBoolSet_length hexp_len (nbaAcceptSet_length A)
  have hbr_par_lt : ∀ j (hj : j < br.length) p, (br[j]).2 = some p → p < j := by
    intro j hj p hp
    dsimp only [br, pitBranched] at hj hp
    by_cases hlt : j < T.length
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map] at hp
      exact ((hwf j hlt).2.2.2.1 p hp).1
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map] at hp
      simp only [List.length_map, List.getElem_range, Option.some.injEq] at hp
      simp only [List.length_append, List.length_map, List.length_range] at hj
      omega
  have hbr_root : ∀ j (hj : j < br.length), j = 0 ↔ (br[j]).2 = none := by
    intro j hj
    dsimp only [br, pitBranched] at hj ⊢
    by_cases hlt : j < T.length
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
      exact (hwf j hlt).2.2.1
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map]
      simp only [List.length_append, List.length_map, List.length_range] at hj
      constructor
      · intro h0; omega
      · intro h; cases h
  obtain ⟨hm_len, hm_meta, hm_mem⟩ := pitMerge_spec q br hbr_lbl_len hbr_par_lt
  have hmeq : pitMerge q br = merged := rfl
  change merged.length = br.length at hm_len
  change ∀ j (hj : j < merged.length),
    (merged[j]).1.length = q ∧ (merged[j]).2 = (br[j]'(by omega)).2 at hm_meta
  change ∀ j (hj : j < merged.length) s,
    memBoolSet (merged[j]).1 s = true ↔
      memBoolSet (br[j]'(by omega)).1 s = true ∧
      (∀ p, (merged[j]).2 = some p →
        memBoolSet (merged.getD p (emptyBoolSet q, none)).1 s = true) ∧
      (∀ k (hk : k < j), (merged[k]).2 = (merged[j]).2 →
        memBoolSet (merged[k]).1 s = false) at hm_mem
  have hm_par_lt : ∀ j (hj : j < merged.length) p, (merged[j]).2 = some p → p < j := by
    intro j hj p hp
    rw [(hm_meta j hj).2] at hp
    exact hbr_par_lt j (by omega) p hp
  have hga := pitGreenAncs_getD q merged hm_par_lt
  have hsurv_parent : ∀ j (hj : j < merged.length) p, surv j = true →
      (merged[j]).2 = some p → surv p = true := by
    intro j hj p hsj hpar
    have hplt : p < j := hm_par_lt j hj p hpar
    have hpm : p < merged.length := lt_trans hplt hj
    dsimp only [surv, pitSurvives] at hsj ⊢
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsj ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hsj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpm, Option.getD_some]
    refine ⟨?_, ?_⟩
    · obtain ⟨s, hs, hsm⟩ := (nonEmptyBoolSet_iff _).mp hsj.1
      have hsp := ((hm_mem j hj s).mp hsm).2.1 p hpar
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpm, Option.getD_some] at hsp
      exact (nonEmptyBoolSet_iff _).mpr
        ⟨s, by rw [(hm_meta p hpm).1]; rw [(hm_meta j hj).1] at hs; exact hs, hsp⟩
    · have hgaj := hga j hj
      rw [hpar] at hgaj
      rw [hgaj, Bool.or_eq_false_iff] at hsj
      exact hsj.2.2
  have hsurv_zero : ∀ j (hj : j < merged.length), surv j = true →
      ∃ _ : 0 < merged.length, surv 0 = true := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj hsj
      by_cases hj0 : j = 0
      · subst hj0; exact ⟨hj, hsj⟩
      · cases hp : (merged[j]).2 with
        | none =>
          rw [(hm_meta j hj).2] at hp
          exact (hj0 ((hbr_root j (by omega)).mpr hp)).elim
        | some p =>
          have hplt : p < j := hm_par_lt j hj p hp
          exact ih p hplt (lt_trans hplt hj) (hsurv_parent j hj p hsj hp)
  set survIdxs := (List.range merged.length).filter surv with hsurvIdxs_def
  have hstep_len : (pitStep A T a).1.length = survIdxs.length := by
    simp [pitStep, survIdxs, surv, gAncs, merged, q]
  have hget_step : ∀ (k : ℕ) (hk : k < (pitStep A T a).1.length),
      ∃ (hj : survIdxs[k]'(by omega) < merged.length),
        surv (survIdxs[k]'(by omega)) = true ∧
        ((pitStep A T a).1[k]'hk) =
          ((merged[survIdxs[k]'(by omega)]'hj).1,
            (merged[survIdxs[k]'(by omega)]'hj).2.map (pitNewIdx surv)) := by
    intro k hk
    have hk_s : k < survIdxs.length := by omega
    have hmem : survIdxs[k]'hk_s ∈ (List.range merged.length).filter surv := List.getElem_mem hk_s
    rw [List.mem_filter, List.mem_range] at hmem
    refine ⟨hmem.1, hmem.2, ?_⟩
    change (survIdxs.map fun idx =>
      let node := merged.getD idx (emptyBoolSet q, none)
      (node.1, node.2.map (pitNewIdx surv)))[k]'(by simpa [List.length_map] using hk_s) = _
    rw [List.getElem_map]
    change ((merged.getD (survIdxs[k]'hk_s) (emptyBoolSet q, none)).1,
      (merged.getD (survIdxs[k]'hk_s) (emptyBoolSet q, none)).2.map (pitNewIdx surv)) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmem.1]
    rfl
  intro i hi
  have hi_s : i < survIdxs.length := by omega
  obtain ⟨hj, hsj, hget_i⟩ := hget_step i hi
  set j := survIdxs[i]'hi_s
  rw [hget_i]
  refine ⟨(hm_meta j hj).1, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [surv, pitSurvives] at hsj
    simp only [Bool.and_eq_true] at hsj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at hsj
    exact hsj.1
  · have hpar_none : (merged[j]).2.map (pitNewIdx surv) = none ↔ (merged[j]).2 = none := by
      cases (merged[j]).2 <;> simp
    rw [hpar_none, (hm_meta j hj).2, ← hbr_root j (by omega)]
    constructor
    · intro hi0
      obtain ⟨h0, hs0⟩ := hsurv_zero j hj hsj
      obtain ⟨h0lt, h0get⟩ := filter_range_getElem_pitNewIdx h0 hs0
      have h0idx : pitNewIdx surv 0 = 0 := by simp [pitNewIdx]
      change survIdxs[i]'hi_s = 0
      subst hi0
      simpa [survIdxs, h0idx] using h0get
    · intro hj0
      have hni := pitNewIdx_getElem_filter_range hi_s
      change pitNewIdx surv j = i at hni
      rw [hj0] at hni
      simp only [pitNewIdx, List.range_zero, List.filter_nil, List.length_nil] at hni
      exact hni.symm
  · intro p' hp'
    cases hp : (merged[j]).2 with
    | none => rw [hp] at hp'; cases hp'
    | some p =>
      rw [hp] at hp'
      simp only [Option.map_some, Option.some.injEq] at hp'
      subst hp'
      have hplt : p < j := hm_par_lt j hj p hp
      have hpm : p < merged.length := lt_trans hplt hj
      have hsp : surv p = true := hsurv_parent j hj p hsj hp
      have hni_j : pitNewIdx surv j = i := pitNewIdx_getElem_filter_range hi_s
      have hp'_lt : pitNewIdx surv p < i := by
        rw [← hni_j]; exact pitNewIdx_lt_of_lt hplt hsp
      refine ⟨hp'_lt, fun s hsm => ?_⟩
      have hsub := ((hm_mem j hj s).mp hsm).2.1 p hp
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpm] at hsub
      have hlt_next : pitNewIdx surv p < (pitStep A T a).1.length := lt_trans hp'_lt hi
      obtain ⟨hjp, _, hget_p⟩ := hget_step (pitNewIdx surv p) hlt_next
      obtain ⟨_, hget_f⟩ := filter_range_getElem_pitNewIdx hpm hsp
      have hsurv_get : survIdxs[pitNewIdx surv p]'(by omega) = p := hget_f
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_next, Option.getD_some, hget_p]
      simp only [hsurv_get]
      exact hsub
  · intro k hk hpar_eq s ⟨hsk, hsj_s⟩
    have hk_s : k < survIdxs.length := by omega
    obtain ⟨hj', hsj', hget_k⟩ := hget_step k (lt_trans hk hi)
    set j' := survIdxs[k]'hk_s
    rw [hget_k] at hpar_eq hsk
    have hj'_lt : j' < j := by
      have hni_k : pitNewIdx surv j' = k := pitNewIdx_getElem_filter_range hk_s
      have hni_i : pitNewIdx surv j = i := pitNewIdx_getElem_filter_range hi_s
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
      · rw [heq] at hni_i; omega
      · have := pitNewIdx_lt_of_lt hgt hsj; omega
    have hpar_orig : (merged[j']).2 = (merged[j]).2 := by
      cases hp1 : (merged[j']).2 with
      | none =>
        cases hp2 : (merged[j]).2 with
        | none => rfl
        | some p2 => rw [hp1, hp2] at hpar_eq; cases hpar_eq
      | some p1 =>
        cases hp2 : (merged[j]).2 with
        | none => rw [hp1, hp2] at hpar_eq; cases hpar_eq
        | some p2 =>
          rw [hp1, hp2] at hpar_eq
          simp only [Option.map_some, Option.some.injEq] at hpar_eq
          have hsp1 := hsurv_parent j' hj' p1 hsj' hp1
          have hsp2 := hsurv_parent j hj p2 hsj hp2
          have hp_eq : p1 = p2 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h12 | h21
            · have := pitNewIdx_lt_of_lt h12 hsp1; omega
            · have := pitNewIdx_lt_of_lt h21 hsp2; omega
          rw [hp_eq]
    have hfalse := ((hm_mem j hj s).mp hsj_s).2.2 j' hj'_lt hpar_orig
    rw [hsk] at hfalse
    cases hfalse
  · have hchild_orig : ∀ (c : ℕ) (hc : c < (pitStep A T a).1.length),
        ((pitStep A T a).1[c]'hc).2 = some i →
        ∃ (jc : ℕ) (hjc : jc < merged.length), surv jc = true ∧
          (merged[jc]'hjc).2 = some j ∧
          ((pitStep A T a).1[c]'hc).1 = (merged[jc]'hjc).1 := by
      intro c hc hpar_c
      obtain ⟨hjc, hsjc, hget_c⟩ := hget_step c hc
      set jc := survIdxs[c]'(by omega)
      rw [hget_c] at hpar_c ⊢
      cases hpc : (merged[jc]).2 with
      | none => rw [hpc] at hpar_c; cases hpar_c
      | some p =>
        rw [hpc] at hpar_c
        simp only [Option.map_some, Option.some.injEq] at hpar_c
        have hsp := hsurv_parent jc hjc p hsjc hpc
        have hni_j : pitNewIdx surv j = i := pitNewIdx_getElem_filter_range hi_s
        have hp_eq : p = j := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h1 | h2
          · have := pitNewIdx_lt_of_lt h1 hsp; omega
          · have := pitNewIdx_lt_of_lt h2 hsj; omega
        subst hp_eq
        exact ⟨jc, hjc, hsjc, hpc, rfl⟩
    by_cases hgrn : pitIsGreen q merged j = true
    · have hsj' := hsj
      dsimp only [surv, pitSurvives] at hsj'
      simp only [Bool.and_eq_true] at hsj'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hsj'
      obtain ⟨s, hs, hms⟩ := (nonEmptyBoolSet_iff _).mp hsj'.1
      rw [(hm_meta j hj).1] at hs
      refine ⟨s, hs, hms, fun c hc hpar_c => ?_⟩
      exfalso
      obtain ⟨jc, hjc, hsjc, hpc, _⟩ := hchild_orig c hc hpar_c
      have hgajc := hga jc hjc
      rw [hpc] at hgajc
      dsimp only at hgajc
      rw [hgrn, Bool.true_or] at hgajc
      dsimp only [surv, pitSurvives] at hsjc
      rw [hgajc] at hsjc
      simp at hsjc
    · have hne_j : nonEmptyBoolSet (merged.getD j (emptyBoolSet q, none)).1 = true := by
        dsimp only [surv, pitSurvives] at hsj
        exact (Bool.and_eq_true _ _).mp hsj |>.1
      dsimp only [pitIsGreen] at hgrn
      rw [hne_j, Bool.true_and] at hgrn
      have hall_false : ((List.range q).all fun s =>
          !memBoolSet (merged.getD j (emptyBoolSet q, none)).1 s ||
            (List.range merged.length).any fun c =>
              (merged.getD c (emptyBoolSet q, none)).2 == some j &&
                memBoolSet (merged.getD c (emptyBoolSet q, none)).1 s) = false :=
        Bool.eq_false_iff.mpr hgrn
      rw [List.all_eq_false] at hall_false
      rcases hall_false with ⟨s, hs_mem, hs_bad⟩
      have hs : s < q := List.mem_range.mp hs_mem
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false', List.any_eq_false,
        List.mem_range, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hs_bad
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hs_bad
      refine ⟨s, hs, hs_bad.1, fun c hc hpar_c => ?_⟩
      obtain ⟨jc, hjc, _, hpc, hlbl_c⟩ := hchild_orig c hc hpar_c
      rw [hlbl_c]
      have hbad := hs_bad.2 jc hjc
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjc, Option.getD_some] at hbad
      rcases hbad with hne_p | hfalse
      · exact (hne_p hpc).elim
      · exact hfalse

theorem pitRun_wf {α : Type*} (A : FinNBA α) (w : ℕ → α) (t : ℕ) :
    PitTreeWF A.numStates (pitRun A w t) := by
  induction t with
  | zero => exact pitInit_wf A
  | succ t ih => exact pitStep_wf A ih (w t)

theorem pitPrio_lt {α : Type*} (A : FinNBA α) (w : ℕ → α) (t : ℕ) :
    pitPrio A w t < 2 * A.numStates + 2 :=
  pitStep_prio_lt A (pitRun A w t) (w t) (pitTreeWF_length_le (pitRun_wf A w t))

theorem pitPrio_ge_one {α : Type*} (A : FinNBA α) (w : ℕ → α) (t : ℕ) :
    1 ≤ pitPrio A w t := by
  dsimp only [pitPrio, pitStep]
  omega

/-! ### Semantic Step-Level Specifications -/

theorem pitBranched_length {α : Type*} (A : FinNBA α) (T : PitTree) (a : α) :
    (pitBranched A T a).length = 2 * T.length := by simp [pitBranched]; omega

theorem pitBranched_getElem_lt {α : Type*} (A : FinNBA α) (T : PitTree) (a : α)
    {j : ℕ} (hj : j < T.length) :
    (pitBranched A T a)[j]'(by rw [pitBranched_length]; omega) =
      (nbaImgSet A (T[j]'hj).1 a, (T[j]'hj).2) := by
  change (T.map (fun node => (nbaImgSet A node.1 a, node.2)) ++
    (List.range T.length).map (fun i =>
      (interBoolSet ((T.map fun node => (nbaImgSet A node.1 a, node.2)).getD i
        (emptyBoolSet A.numStates, none)).1 (nbaAcceptSet A), some i)))[j]'(by simp; omega) = _
  rw [List.getElem_append_left (by simp [hj]), List.getElem_map]

theorem pitBranched_getElem_add {α : Type*} (A : FinNBA α) (T : PitTree) (a : α)
    {i : ℕ} (hi : i < T.length) :
    (pitBranched A T a)[T.length + i]'(by rw [pitBranched_length]; omega) =
      (interBoolSet (nbaImgSet A (T[i]'hi).1 a) (nbaAcceptSet A), some i) := by
  change (T.map (fun node => (nbaImgSet A node.1 a, node.2)) ++
    (List.range T.length).map (fun i =>
      (interBoolSet ((T.map fun node => (nbaImgSet A node.1 a, node.2)).getD i
        (emptyBoolSet A.numStates, none)).1 (nbaAcceptSet A), some i)))[T.length + i]'(by
      simp; omega) = _
  rw [List.getElem_append_right (by simp), List.getElem_map]
  simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
    List.getElem_map]

theorem pitSurvives_iff (q : ℕ) (merged : PitTree) (gAncs : List Bool) (j : ℕ) :
    pitSurvives q merged gAncs j = true ↔
      nonEmptyBoolSet (merged.getD j (emptyBoolSet q, none)).1 = true ∧
      gAncs.getD j false = false := by simp [pitSurvives]

theorem pitIsGreen_iff (q : ℕ) (merged : PitTree) (j : ℕ) :
    pitIsGreen q merged j = true ↔
      nonEmptyBoolSet (merged.getD j (emptyBoolSet q, none)).1 = true ∧
      ∀ s < q, memBoolSet (merged.getD j (emptyBoolSet q, none)).1 s = true →
        ∃ c < merged.length,
          (merged.getD c (emptyBoolSet q, none)).2 = some j ∧
          memBoolSet (merged.getD c (emptyBoolSet q, none)).1 s = true := by
  simp only [pitIsGreen, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_true, beq_iff_eq]
  refine and_congr_right fun _ => forall₂_congr fun s _ => ?_
  constructor
  · rintro (hf | ⟨c, hc, hpar, hmem⟩) hs
    · rw [hs] at hf; cases hf
    · exact ⟨c, hc, hpar, hmem⟩
  · intro h
    cases hm : memBoolSet (merged.getD j (emptyBoolSet q, none)).1 s
    · left; rfl
    · right; exact h hm

theorem pitStep_fst_length {α : Type*} (A : FinNBA α) (T : PitTree) (a : α) :
    (pitStep A T a).1.length =
      ((List.range (pitMerged A T a).length).filter
        (pitSurvives A.numStates (pitMerged A T a)
          (pitGreenAncs A.numStates (pitMerged A T a)))).length := by simp [pitStep]

theorem pitStep_fst_getElem_pitNewIdx {α : Type*} (A : FinNBA α) (T : PitTree) (a : α)
    {j : ℕ} (hj : j < (pitMerged A T a).length)
    (hsurv : pitSurvives A.numStates (pitMerged A T a)
      (pitGreenAncs A.numStates (pitMerged A T a)) j = true) :
    ∃ hlt : pitNewIdx (pitSurvives A.numStates (pitMerged A T a)
        (pitGreenAncs A.numStates (pitMerged A T a))) j < (pitStep A T a).1.length,
      (pitStep A T a).1[pitNewIdx (pitSurvives A.numStates (pitMerged A T a)
        (pitGreenAncs A.numStates (pitMerged A T a))) j]'hlt =
      (((pitMerged A T a)[j]'hj).1,
        ((pitMerged A T a)[j]'hj).2.map (pitNewIdx (pitSurvives A.numStates (pitMerged A T a)
          (pitGreenAncs A.numStates (pitMerged A T a))))) := by
  set merged := pitMerged A T a
  set surv := pitSurvives A.numStates merged (pitGreenAncs A.numStates merged)
  obtain ⟨hlt_f, hget_f⟩ := filter_range_getElem_pitNewIdx hj hsurv
  have hlt : pitNewIdx surv j < (pitStep A T a).1.length := by rw [pitStep_fst_length]; exact hlt_f
  refine ⟨hlt, ?_⟩
  change (((List.range merged.length).filter surv).map fun idx =>
    let node := merged.getD idx (emptyBoolSet A.numStates, none)
    (node.1, node.2.map (pitNewIdx surv)))[pitNewIdx surv j]'(by
      simpa [List.length_map] using hlt_f) = _
  rw [List.getElem_map]
  simp only [hget_f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rfl

theorem pitStep_fst_preimage {α : Type*} (A : FinNBA α) (T : PitTree) (a : α)
    {i : ℕ} (hi : i < (pitStep A T a).1.length) :
    ∃ (j : ℕ) (hj : j < (pitMerged A T a).length),
      pitSurvives A.numStates (pitMerged A T a)
        (pitGreenAncs A.numStates (pitMerged A T a)) j = true ∧
      pitNewIdx (pitSurvives A.numStates (pitMerged A T a)
        (pitGreenAncs A.numStates (pitMerged A T a))) j = i ∧
      (pitStep A T a).1[i]'hi =
        (((pitMerged A T a)[j]'hj).1,
          ((pitMerged A T a)[j]'hj).2.map (pitNewIdx (pitSurvives A.numStates (pitMerged A T a)
            (pitGreenAncs A.numStates (pitMerged A T a))))) := by
  set merged := pitMerged A T a
  set surv := pitSurvives A.numStates merged (pitGreenAncs A.numStates merged)
  have hi_f : i < ((List.range merged.length).filter surv).length := by
    rwa [pitStep_fst_length] at hi
  let j := ((List.range merged.length).filter surv)[i]'hi_f
  have hmem : j ∈ (List.range merged.length).filter surv := List.getElem_mem hi_f
  rw [List.mem_filter, List.mem_range] at hmem
  have hni : pitNewIdx surv j = i := pitNewIdx_getElem_filter_range hi_f
  obtain ⟨hlt, hget⟩ := pitStep_fst_getElem_pitNewIdx A T a hmem.1 hmem.2
  refine ⟨j, hmem.1, hmem.2, hni, ?_⟩
  exact (show (pitStep A T a).1[i]'hi = (pitStep A T a).1[pitNewIdx surv j]'hlt by
    congr 1; exact hni.symm).trans hget

theorem pitStep_snd_eq {α : Type*} (A : FinNBA α) (T : PitTree) (a : α) :
    (pitStep A T a).2 =
      min (2 * findMinNat T.length A.numStates (fun j =>
            !nonEmptyBoolSet ((pitMerged A T a).getD j (emptyBoolSet A.numStates, none)).1) + 1)
          (2 * findMinNat T.length A.numStates (fun j =>
            pitSurvives A.numStates (pitMerged A T a)
              (pitGreenAncs A.numStates (pitMerged A T a)) j &&
            pitIsGreen A.numStates (pitMerged A T a) j) + 2) := by rfl

end Papers.arxiv_2207_09707
