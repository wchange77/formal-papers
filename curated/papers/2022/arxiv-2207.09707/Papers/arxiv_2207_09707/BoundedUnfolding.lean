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

public import Papers.arxiv_2207_09707.Defs
import Mathlib.Tactic.Linarith

/-!
# Bounded Resources, Arena Unfolding, and Proposition 4

Formalizes Section 4 (`sec:bounded-resources`) of `arXiv:2207.09707`: bounded resource updates
`⊕_B`, bounded multi-energy careful cooperative rational synthesis, the finite unfolding arena
`Ĝ` with bottom state `⊥`, and Proposition 4 (`prop:correctness`).

## Main definitions

* `Papers.arxiv_2207_09707.boundedAdd`, `Arena.playBoundedCost`, `Arena.boundedMultiEnergy`:
  capacity-capped resource arithmetic `⊕_B` and bounded multi-energy objective.
* `Papers.arxiv_2207_09707.Arena.IsBoundedCarefulSolution`, `HasBoundedCarefulSolution`:
  bounded careful cooperative rational synthesis.
* `Papers.arxiv_2207_09707.UnfoldState`, `unfoldingArena`, `unfoldObj`, `liftLTL`:
  the cost-free unfolded arena `Ĝ` and lifted objectives `Obj ∧ ¬◇⊥`.

## Main results

* `Papers.arxiv_2207_09707.unfoldingArena_isSerial`: seriality of `Ĝ`.
* `Papers.arxiv_2207_09707.eval_liftLTL_iff`: equivalence between `liftLTL φ` and `unfoldObj`.
* `Papers.arxiv_2207_09707.hasBoundedCarefulSolution_iff_exists_unfolding_nash`:
  Proposition 4 (`prop:correctness`).

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

/-- Capacity-bounded vector addition `c ⊕_B w`: coordinatewise `min (c r + w r) B_r`
(Section 4). -/
def boundedAdd {d : ℕ} (B : Fin d → ℕ) (c w : Fin d → ℤ) : Fin d → ℤ :=
  fun r => min (c r + w r) (B r : ℤ)

namespace Arena

variable {S P AP : Type*} (G : Arena S P AP)

/-- Bounded multi-resource cost vector along the prefix `π[..k]` (Section 4):
`cost_B(s₀) = 0`, `cost_B(s₀ … sₖ₊₁) = cost_B(s₀ … sₖ) ⊕_B cost(sₖ, sₖ₊₁)`. -/
def playBoundedCost {d : ℕ} (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ) (π : ℕ → S) :
    ℕ → Fin d → ℤ
  | 0 => fun _ => 0
  | k + 1 => boundedAdd B (playBoundedCost cost B π k) (cost (π k) (π (k + 1)))

@[simp]
theorem playBoundedCost_zero {d : ℕ} (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ) (π : ℕ → S)
    (r : Fin d) : playBoundedCost cost B π 0 r = 0 := by
  rfl

theorem playBoundedCost_succ {d : ℕ} (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ) (π : ℕ → S)
    (k : ℕ) (r : Fin d) :
    playBoundedCost cost B π (k + 1) r =
      min (playBoundedCost cost B π k r + cost (π k) (π (k + 1)) r) (B r : ℤ) := by
  rfl

/-- Bounded multi-resource cost along a finite history `h` starting from `s₀`. -/
def historyBoundedCost {d : ℕ} (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ) :
    List S → Fin d → ℤ
  | [] => fun _ => 0
  | [_] => fun _ => 0
  | s :: t :: rest =>
      (rest.foldl (fun (acc : S × (Fin d → ℤ)) u =>
        (u, boundedAdd B acc.2 (cost acc.1 u))) (t, boundedAdd B (fun _ => 0) (cost s t))).2

private theorem historyBoundedCost_append {d : ℕ} (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ)
    (h : List S) (s t : S) :
    historyBoundedCost cost B (h ++ [s, t]) =
      boundedAdd B (historyBoundedCost cost B (h ++ [s])) (cost s t) := by
  cases h with
  | nil => simp [historyBoundedCost]
  | cons a l =>
    cases l with
    | nil => simp [historyBoundedCost]
    | cons b l' =>
      simp only [List.cons_append, historyBoundedCost]
      have hl : l' ++ [s, t] = (l' ++ [s]) ++ [t] := by simp
      rw [hl, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hfst : ((l' ++ [s]).foldl
          (fun (acc : S × (Fin d → ℤ)) u => (u, boundedAdd B acc.2 (cost acc.1 u)))
          (b, boundedAdd B (fun _ => 0) (cost a b))).1 = s := by
        simp [List.foldl_append]
      rw [hfst]

theorem historyBoundedCost_prefixOf {d : ℕ} (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ)
    (π : ℕ → S) (k : ℕ) :
    historyBoundedCost cost B (prefixOf π k) = playBoundedCost cost B π k := by
  induction k with
  | zero =>
    funext r
    simp [historyBoundedCost, playBoundedCost]
  | succ k ih =>
    cases k with
    | zero =>
      funext r
      simp [prefixOf_succ, prefixOf_zero, historyBoundedCost, playBoundedCost]
    | succ k =>
      have h1 : prefixOf π (k + 2) = prefixOf π k ++ [π (k + 1), π (k + 2)] := by
        simp [prefixOf_succ]
      have h2 : prefixOf π (k + 1) = prefixOf π k ++ [π (k + 1)] := prefixOf_succ π k
      rw [h1, historyBoundedCost_append, ← h2, ih]
      rfl

theorem playBoundedCost_le_bound {d : ℕ} (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ) (π : ℕ → S)
    (k : ℕ) (r : Fin d) : playBoundedCost cost B π k r ≤ (B r : ℤ) := by
  cases k with
  | zero => simp
  | succ k => exact min_le_right _ _

theorem playBoundedCost_nonneg_succ_iff {d : ℕ} (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ)
    (π : ℕ → S) (k : ℕ) (r : Fin d) :
    0 ≤ playBoundedCost cost B π (k + 1) r ↔
      0 ≤ playBoundedCost cost B π k r + cost (π k) (π (k + 1)) r := by
  rw [playBoundedCost_succ, le_min_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, Int.natCast_nonneg (B r)⟩⟩

/-- Multi-energy objective under bounded capacities `B`: plays whose bounded cost stays
non-negative at every step and in every coordinate (Section 4). -/
def boundedMultiEnergy {d : ℕ} (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ) : Objective S :=
  {π | π ∈ G.Plays ∧ ∀ (k : ℕ) (r : Fin d), 0 ≤ playBoundedCost cost B π k r}

theorem mem_boundedMultiEnergy_iff {d : ℕ} (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ)
    (π : ℕ → S) :
    π ∈ G.boundedMultiEnergy cost B ↔
      π ∈ G.Plays ∧ ∀ (k : ℕ) (r : Fin d), 0 ≤ playBoundedCost cost B π k r := by
  rfl

/-- A strategy profile `σ` is a solution to the bounded careful cooperative rational synthesis
problem with cost `cost`, capacities `B`, player objectives `obj`, and global objective
`globalObj` (Section 4). -/
def IsBoundedCarefulSolution [DecidableEq P] {d : ℕ} (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ)
    (obj : P → Objective S) (globalObj : Objective S) (σ : G.Profile) : Prop :=
  ∃ π : ℕ → S, G.IsOutcome σ π ∧
    π ∈ G.boundedMultiEnergy cost B ∧ π ∈ globalObj ∧
    ∀ (i : P) (σ' : G.Strategy i) (π' : ℕ → S),
      G.IsOutcome (G.updateProfile σ i σ') π' →
      π' ∈ obj i → π' ∈ G.boundedMultiEnergy cost B → π ∈ obj i

theorem isBoundedCarefulSolution_iff [DecidableEq P] {d : ℕ} (cost : S → S → Fin d → ℤ)
    (B : Fin d → ℕ) (obj : P → Objective S) (globalObj : Objective S) (σ : G.Profile) :
    G.IsBoundedCarefulSolution cost B obj globalObj σ ↔
      ∃ π : ℕ → S, G.IsOutcome σ π ∧
        π ∈ G.boundedMultiEnergy cost B ∧ π ∈ globalObj ∧
        ∀ (i : P) (σ' : G.Strategy i) (π' : ℕ → S),
          G.IsOutcome (G.updateProfile σ i σ') π' →
          π' ∈ obj i → π' ∈ G.boundedMultiEnergy cost B → π ∈ obj i := by
  rfl

/-- Existence of a solution to the bounded careful cooperative rational synthesis problem. -/
def HasBoundedCarefulSolution [DecidableEq P] {d : ℕ} (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ)
    (obj : P → Objective S) (globalObj : Objective S) : Prop :=
  ∃ σ : G.Profile, G.IsBoundedCarefulSolution cost B obj globalObj σ

theorem hasBoundedCarefulSolution_iff [DecidableEq P] {d : ℕ} (cost : S → S → Fin d → ℤ)
    (B : Fin d → ℕ) (obj : P → Objective S) (globalObj : Objective S) :
    G.HasBoundedCarefulSolution cost B obj globalObj ↔
      ∃ σ : G.Profile, G.IsBoundedCarefulSolution cost B obj globalObj σ := by
  rfl

end Arena

/-! ### Unfolding Arena `Ĝ` (Section 4) -/

/-- State space `Ŝ = (S × ∏ r, {0, …, B_r}) ∪ {⊥}` of the unfolded arena `Ĝ` (Section 4).
`Sum.inr ()` represents the error sink `⊥`. -/
abbrev UnfoldState (S : Type*) {d : ℕ} (B : Fin d → ℕ) :=
  (S × (∀ r : Fin d, Fin (B r + 1))) ⊕ Unit

/-- State-projection from `UnfoldState S B` to `S` (using fallback `s₀` on `⊥`). -/
def unfoldProjState {S : Type*} {d : ℕ} {B : Fin d → ℕ} (s₀ : S) : UnfoldState S B → S
  | Sum.inl (s, _) => s
  | Sum.inr () => s₀

@[simp]
theorem unfoldProjState_inl {S : Type*} {d : ℕ} {B : Fin d → ℕ} (s₀ s : S)
    (c : ∀ r : Fin d, Fin (B r + 1)) : unfoldProjState s₀ (Sum.inl (s, c)) = s := by rfl

@[simp]
theorem unfoldProjState_inr {S : Type*} {d : ℕ} {B : Fin d → ℕ} (s₀ : S) :
    unfoldProjState (B := B) s₀ (Sum.inr ()) = s₀ := by rfl

/-- Edge relation `Ê` of the unfolded arena `Ĝ` (Section 4). -/
def unfoldingEdges {S P AP : Type*} {d : ℕ} (G : Arena S P AP) (cost : S → S → Fin d → ℤ)
    (B : Fin d → ℕ) : UnfoldState S B → UnfoldState S B → Prop
  | Sum.inl (s, c), Sum.inl (s', c') =>
      G.edges s s' ∧
        ∀ r : Fin d,
          0 ≤ (c r : ℤ) + cost s s' r ∧
          (c' r : ℤ) = min ((c r : ℤ) + cost s s' r) (B r : ℤ)
  | Sum.inl (s, c), Sum.inr () =>
      ∃ s' : S, G.edges s s' ∧ ∃ r : Fin d, (c r : ℤ) + cost s s' r < 0
  | Sum.inr (), Sum.inr () => True
  | Sum.inr (), Sum.inl _ => False

theorem unfoldingEdges_inl_inl {S P AP : Type*} {d : ℕ} (G : Arena S P AP)
    (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ) (s s' : S)
    (c c' : ∀ r : Fin d, Fin (B r + 1)) :
    unfoldingEdges G cost B (Sum.inl (s, c)) (Sum.inl (s', c')) ↔
      G.edges s s' ∧ ∀ r : Fin d,
        0 ≤ (c r : ℤ) + cost s s' r ∧
        (c' r : ℤ) = min ((c r : ℤ) + cost s s' r) (B r : ℤ) := by exact Iff.rfl

theorem unfoldingEdges_inl_inr {S P AP : Type*} {d : ℕ} (G : Arena S P AP)
    (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ) (s : S)
    (c : ∀ r : Fin d, Fin (B r + 1)) :
    unfoldingEdges G cost B (Sum.inl (s, c)) (Sum.inr ()) ↔
      ∃ s' : S, G.edges s s' ∧ ∃ r : Fin d, (c r : ℤ) + cost s s' r < 0 := by exact Iff.rfl

theorem unfoldingEdges_inr_inr {S P AP : Type*} {d : ℕ} (G : Arena S P AP)
    (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ) :
    unfoldingEdges G cost B (Sum.inr ()) (Sum.inr ()) := by trivial

theorem not_unfoldingEdges_inr_inl {S P AP : Type*} {d : ℕ} (G : Arena S P AP)
    (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ) (s' : S)
    (c' : ∀ r : Fin d, Fin (B r + 1)) :
    ¬ unfoldingEdges G cost B (Sum.inr ()) (Sum.inl (s', c')) := by intro h; exact h

/-- The cost-free unfolded multi-player arena `Ĝ` with bottom state `⊥` controlled by `p0`
(Section 4). Atomic propositions are `AP ⊕ Unit`, where `Sum.inr ()` labels `⊥`. -/
def unfoldingArena {S P AP : Type*} {d : ℕ} (G : Arena S P AP) (cost : S → S → Fin d → ℤ)
    (B : Fin d → ℕ) (p0 : P) : Arena (UnfoldState S B) P (AP ⊕ Unit) where
  owner
    | Sum.inl (s, _) => G.owner s
    | Sum.inr () => p0
  init := Sum.inl (G.init, fun _ => ⟨0, Nat.succ_pos _⟩)
  edges := unfoldingEdges G cost B
  label
    | Sum.inl (s, _) => Sum.inl '' G.label s
    | Sum.inr () => {Sum.inr ()}

theorem unfoldingArena_init {S P AP : Type*} {d : ℕ} (G : Arena S P AP)
    (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ) (p0 : P) :
    (unfoldingArena G cost B p0).init = Sum.inl (G.init, fun _ => ⟨0, Nat.succ_pos _⟩) := by rfl

theorem unfoldingArena_owner_inl {S P AP : Type*} {d : ℕ} (G : Arena S P AP)
    (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ) (p0 : P) (s : S)
    (c : ∀ r : Fin d, Fin (B r + 1)) :
    (unfoldingArena G cost B p0).owner (Sum.inl (s, c)) = G.owner s := by rfl

theorem unfoldingArena_owner_inr {S P AP : Type*} {d : ℕ} (G : Arena S P AP)
    (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ) (p0 : P) :
    (unfoldingArena G cost B p0).owner (Sum.inr ()) = p0 := by rfl

theorem unfoldingArena_edges {S P AP : Type*} {d : ℕ} (G : Arena S P AP)
    (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ) (p0 : P) (u v : UnfoldState S B) :
    (unfoldingArena G cost B p0).edges u v ↔ unfoldingEdges G cost B u v := by exact Iff.rfl

/-- Seriality of `G` implies seriality of the unfolded arena `Ĝ`. -/
theorem unfoldingArena_isSerial {S P AP : Type*} {d : ℕ} (G : Arena S P AP)
    (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ) (p0 : P) (hser : G.IsSerial) :
    (unfoldingArena G cost B p0).IsSerial := by
  rw [Arena.isSerial_iff]
  intro u
  rcases u with ⟨s, c⟩ | ⟨⟩
  · obtain ⟨s', hs'⟩ := hser.exists_edge s
    by_cases hneg : ∃ r : Fin d, (c r : ℤ) + cost s s' r < 0
    · exact ⟨Sum.inr (), s', hs', hneg⟩
    · push Not at hneg
      let c' : ∀ r : Fin d, Fin (B r + 1) := fun r =>
        ⟨(min ((c r : ℤ) + cost s s' r) (B r : ℤ)).toNat, by
          have hle : min ((c r : ℤ) + cost s s' r) (B r : ℤ) ≤ (B r : ℤ) := min_le_right _ _
          have hnn : 0 ≤ min ((c r : ℤ) + cost s s' r) (B r : ℤ) :=
            le_min (hneg r) (Int.natCast_nonneg (B r))
          omega⟩
      refine ⟨Sum.inl (s', c'), hs', fun r => ⟨hneg r, ?_⟩⟩
      have hnn : 0 ≤ min ((c r : ℤ) + cost s s' r) (B r : ℤ) :=
        le_min (hneg r) (Int.natCast_nonneg (B r))
      exact Int.toNat_of_nonneg hnn
  · exact ⟨Sum.inr (), trivial⟩

/-- A play in `Ĝ` avoids the bottom state `⊥` (`¬◇⊥`). -/
def avoidBot {S : Type*} {d : ℕ} {B : Fin d → ℕ} (πu : ℕ → UnfoldState S B) : Prop :=
  ∀ k : ℕ, πu k ≠ Sum.inr ()

theorem avoidBot_iff {S : Type*} {d : ℕ} {B : Fin d → ℕ} (πu : ℕ → UnfoldState S B) :
    avoidBot πu ↔ ∀ k : ℕ, πu k ≠ Sum.inr () := by exact Iff.rfl

/-- Objective lifted to `Ĝ`: the play never visits `⊥` and its projected state sequence satisfies
`obj` (Section 4, `Obj ∧ ¬◇⊥`). -/
def unfoldObj {S P AP : Type*} {d : ℕ} {B : Fin d → ℕ} (G : Arena S P AP)
    (obj : Arena.Objective S) : Arena.Objective (UnfoldState S B) :=
  {πu | avoidBot πu ∧ (fun k => unfoldProjState G.init (πu k)) ∈ obj}

theorem mem_unfoldObj_iff {S P AP : Type*} {d : ℕ} {B : Fin d → ℕ} (G : Arena S P AP)
    (obj : Arena.Objective S) (πu : ℕ → UnfoldState S B) :
    πu ∈ unfoldObj G obj ↔ avoidBot πu ∧ (fun k => unfoldProjState G.init (πu k)) ∈ obj := by
  exact Iff.rfl

/-- LTL translation `φ ∧ ¬◇⊥` of an LTL formula `φ` to the unfolded arena `Ĝ`. -/
def liftLTL {AP : Type*} (φ : LTLFormula AP) : LTLFormula (AP ⊕ Unit) :=
  (φ.mapAtoms Sum.inl).and (.not (.eventually (.atom (Sum.inr ()))))

theorem eval_liftLTL_iff {S P AP : Type*} {d : ℕ} (G : Arena S P AP)
    (cost : S → S → Fin d → ℤ) (B : Fin d → ℕ) (p0 : P)
    (φ : LTLFormula AP) (πu : ℕ → UnfoldState S B) :
    LTLFormula.eval (unfoldingArena G cost B p0).label πu (liftLTL φ) ↔
      πu ∈ unfoldObj G (φ.objective G) := by
  have hbot : ¬ LTLFormula.eval (unfoldingArena G cost B p0).label πu
      (.eventually (.atom (Sum.inr ()))) ↔ avoidBot πu := by
    rw [LTLFormula.eval_eventually]
    simp only [LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero, not_exists]
    constructor
    · intro h k hbotk
      apply h k
      rw [hbotk]
      simp [unfoldingArena]
    · intro h k hmem
      cases hpk : πu k with
      | inr u => exact h k hpk
      | inl p =>
        rw [hpk] at hmem
        simp [unfoldingArena] at hmem
  simp only [liftLTL, LTLFormula.eval_and, LTLFormula.eval_not, hbot, unfoldObj, Set.mem_ofPred_eq,
    LTLFormula.mem_objective_iff, and_comm]
  refine and_congr_right fun havoid => ?_
  rw [LTLFormula.eval_mapAtoms]
  have hlab : ∀ k, (Sum.inl ⁻¹' (unfoldingArena G cost B p0).label (πu k)) =
      G.label (unfoldProjState G.init (πu k)) := by
    intro k
    cases hpk : πu k with
    | inr u => exact (havoid k hpk).elim
    | inl p =>
      rcases p with ⟨s, c⟩
      ext a
      simp [unfoldingArena, unfoldProjState]
  suffices ∀ (ψ : LTLFormula AP) (i : ℕ),
      LTLFormula.eval (fun u => Sum.inl ⁻¹' (unfoldingArena G cost B p0).label u)
        (LTLFormula.shift πu i) ψ ↔
      LTLFormula.eval G.label (LTLFormula.shift (fun k => unfoldProjState G.init (πu k)) i) ψ by
    simpa using this φ 0
  intro ψ
  induction ψ with
  | atom a =>
    intro i
    simp [hlab]
  | not ψ ih =>
    intro i
    simp [ih i]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro i
    simp [ih₁ i, ih₂ i]
  | next ψ ih =>
    intro i
    simp [LTLFormula.shift_shift, ih (i + 1)]
  | untl ψ₁ ψ₂ ih₁ ih₂ =>
    intro i
    simp only [LTLFormula.eval_untl, LTLFormula.shift_shift]
    exact exists_congr fun j => and_congr (ih₂ (i + j)) (forall₂_congr fun m _ => ih₁ (i + m))

/-! ### Projection and Lifting Bijection Between Safe Plays and `⊥`-Free Plays -/

section UnfoldCorrespondence

variable {S P AP : Type*} {d : ℕ} (G : Arena S P AP) (cost : S → S → Fin d → ℤ)
  (B : Fin d → ℕ) (p0 : P)

private def isSafeHist (h : List S) : Prop :=
  ∃ π ∈ G.boundedMultiEnergy cost B, ∃ k : ℕ, h = Arena.prefixOf π k

private def liftPlay (π : ℕ → S) (hπ : π ∈ G.boundedMultiEnergy cost B) :
    ℕ → UnfoldState S B :=
  fun k =>
    Sum.inl (π k, fun r =>
      ⟨(Arena.playBoundedCost cost B π k r).toNat, by
        have hle := Arena.playBoundedCost_le_bound cost B π k r
        have hnn := hπ.2 k r
        omega⟩)

private theorem liftPlay_mem_Plays (π : ℕ → S) (hπ : π ∈ G.boundedMultiEnergy cost B) :
    liftPlay G cost B π hπ ∈ (unfoldingArena G cost B p0).Plays := by
  rw [Arena.mem_Plays_iff]
  refine ⟨?_, fun k => ?_⟩
  · simp [liftPlay, unfoldingArena, G.mem_Plays_init hπ.1]
  · refine ⟨G.mem_Plays_edge hπ.1 k, fun r => ?_⟩
    have hnn_k := hπ.2 k r
    have hnn_k1 := hπ.2 (k + 1) r
    have hcast_k : ((Arena.playBoundedCost cost B π k r).toNat : ℤ) =
        Arena.playBoundedCost cost B π k r := Int.toNat_of_nonneg hnn_k
    have hcast_k1 : ((Arena.playBoundedCost cost B π (k + 1) r).toNat : ℤ) =
        Arena.playBoundedCost cost B π (k + 1) r := Int.toNat_of_nonneg hnn_k1
    rw [hcast_k, hcast_k1]
    exact ⟨(Arena.playBoundedCost_nonneg_succ_iff cost B π k r).mp hnn_k1,
      Arena.playBoundedCost_succ cost B π k r⟩

private theorem liftPlay_avoidBot (π : ℕ → S) (hπ : π ∈ G.boundedMultiEnergy cost B) :
    avoidBot (liftPlay G cost B π hπ) := by
  intro k h
  simp [liftPlay] at h

private theorem proj_liftPlay (π : ℕ → S) (hπ : π ∈ G.boundedMultiEnergy cost B) :
    (fun k => unfoldProjState G.init (liftPlay G cost B π hπ k)) = π := by
  funext k
  rfl

private theorem proj_mem_boundedMultiEnergy {πu : ℕ → UnfoldState S B}
    (hπu : πu ∈ (unfoldingArena G cost B p0).Plays) (havoid : avoidBot πu) :
    (fun k => unfoldProjState G.init (πu k)) ∈ G.boundedMultiEnergy cost B ∧
    ∀ k (s : S) (c : ∀ r : Fin d, Fin (B r + 1)),
      πu k = Sum.inl (s, c) →
      ∀ r : Fin d, (c r : ℤ) =
        Arena.playBoundedCost cost B (fun m => unfoldProjState G.init (πu m)) k r := by
  have hcost : ∀ k (s : S) (c : ∀ r : Fin d, Fin (B r + 1)),
      πu k = Sum.inl (s, c) →
      ∀ r : Fin d, (c r : ℤ) =
        Arena.playBoundedCost cost B (fun m => unfoldProjState G.init (πu m)) k r := by
    intro k
    induction k with
    | zero =>
      intro s c h0 r
      have hinit : πu 0 = (unfoldingArena G cost B p0).init :=
        (unfoldingArena G cost B p0).mem_Plays_init hπu
      rw [h0] at hinit
      simp only [unfoldingArena, Sum.inl.injEq, Prod.mk.injEq] at hinit
      rcases hinit with ⟨_, hc⟩
      subst hc
      simp
    | succ k ih =>
      intro s' c' hk1 r
      cases hk : πu k with
      | inr u => exact (havoid k hk).elim
      | inl p =>
        rcases p with ⟨s, c⟩
        have hedge := (unfoldingArena G cost B p0).mem_Plays_edge hπu k
        rw [hk, hk1] at hedge
        rcases hedge with ⟨_, hstep⟩
        have hr := (hstep r).2
        rw [ih s c hk r] at hr
        rw [Arena.playBoundedCost_succ]
        simpa [hk, hk1, unfoldProjState] using hr
  refine ⟨⟨(G.mem_Plays_iff).mpr ⟨?_, ?_⟩, ?_⟩, hcost⟩
  · have hinit := (unfoldingArena G cost B p0).mem_Plays_init hπu
    rw [hinit]
    rfl
  · intro k
    cases hk : πu k with
    | inr u => exact (havoid k hk).elim
    | inl p =>
      cases hk1 : πu (k + 1) with
      | inr u => exact (havoid (k + 1) hk1).elim
      | inl p' =>
        have hedge := (unfoldingArena G cost B p0).mem_Plays_edge hπu k
        rw [hk, hk1] at hedge
        simpa [unfoldProjState] using hedge.1
  · intro k r
    cases hk : πu k with
    | inr u => exact (havoid k hk).elim
    | inl p =>
      rcases p with ⟨s, c⟩
      rw [← hcost k s c hk r]
      exact Int.natCast_nonneg (c r)

private theorem liftPlay_proj_eq {πu : ℕ → UnfoldState S B}
    (hπu : πu ∈ (unfoldingArena G cost B p0).Plays) (havoid : avoidBot πu) :
    liftPlay G cost B (fun k => unfoldProjState G.init (πu k))
      (proj_mem_boundedMultiEnergy G cost B p0 hπu havoid).1 = πu := by
  funext k
  cases hk : πu k with
  | inr u => exact (havoid k hk).elim
  | inl p =>
    rcases p with ⟨s, c⟩
    have hcost := (proj_mem_boundedMultiEnergy G cost B p0 hπu havoid).2 k s c hk
    simp only [liftPlay, hk, unfoldProjState, Sum.inl.injEq, Prod.mk.injEq, true_and]
    funext r
    apply Fin.ext
    dsimp only
    have hr : (c r : ℤ) =
        Arena.playBoundedCost cost B (fun m => unfoldProjState G.init (πu m)) k r := hcost r
    change (Arena.playBoundedCost cost B (fun m => unfoldProjState G.init (πu m)) k r).toNat =
      (c r : ℕ)
    omega

private noncomputable def liftHist (h : List S) : List (UnfoldState S B) := by
  classical
  exact if hsafe : isSafeHist G cost B h then
    let π := Classical.choose hsafe
    let hπ := Classical.choose_spec hsafe
    let k := Classical.choose hπ.2
    Arena.prefixOf (liftPlay G cost B π hπ.1) k
  else []

private theorem liftHist_prefixOf (π : ℕ → S) (hπ : π ∈ G.boundedMultiEnergy cost B) (k : ℕ) :
    liftHist G cost B (Arena.prefixOf π k) = Arena.prefixOf (liftPlay G cost B π hπ) k := by
  have hsafe : isSafeHist G cost B (Arena.prefixOf π k) := ⟨π, hπ, k, rfl⟩
  simp only [liftHist, hsafe, ↓reduceDIte]
  set π' := Classical.choose hsafe
  have hπ' := Classical.choose_spec hsafe
  set k' := Classical.choose hπ'.2
  have hk' : Arena.prefixOf π k = Arena.prefixOf π' k' := Classical.choose_spec hπ'.2
  have hlen : k' = k := by
    have := congrArg List.length hk'
    simp at this
    exact this.symm
  rw [hlen] at hk' ⊢
  have hagree : ∀ j ≤ k, π j = π' j := Arena.prefixOf_eq_iff.mp hk'
  have hcost_eq : ∀ j ≤ k, Arena.playBoundedCost cost B π j =
      Arena.playBoundedCost cost B π' j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      funext r
      rw [Arena.playBoundedCost_succ, Arena.playBoundedCost_succ, ih (by omega),
        hagree j (by omega), hagree (j + 1) hj]
  apply Arena.prefixOf_eq_iff.mpr
  intro j hj
  simp only [liftPlay]
  have h1 : π' j = π j := (hagree j hj).symm
  have h2 : Arena.playBoundedCost cost B π' j = Arena.playBoundedCost cost B π j :=
    (hcost_eq j hj).symm
  simp only [Sum.inl.injEq, Prod.mk.injEq]
  refine ⟨h1, ?_⟩
  funext r
  apply Fin.ext
  change (Arena.playBoundedCost cost B π' j r).toNat = (Arena.playBoundedCost cost B π j r).toNat
  rw [h2]

private def projHist {B : Fin d → ℕ} (hu : List (UnfoldState S B)) : List S :=
  hu.map (unfoldProjState G.init)

private theorem projHist_prefixOf (πu : ℕ → UnfoldState S B) (k : ℕ) :
    projHist G (Arena.prefixOf πu k) =
      Arena.prefixOf (fun m => unfoldProjState G.init (πu m)) k := by
  induction k with
  | zero => simp [projHist, Arena.prefixOf_zero]
  | succ k ih =>
    rw [Arena.prefixOf_succ, Arena.prefixOf_succ]
    simp only [projHist, List.map_append, List.map_cons, List.map_nil]
    rw [← ih]; rfl

private theorem projHist_liftPlay_prefixOf (π : ℕ → S) (hπ : π ∈ G.boundedMultiEnergy cost B)
    (k : ℕ) :
    projHist G (Arena.prefixOf (liftPlay G cost B π hπ) k) = Arena.prefixOf π k := by
  rw [projHist_prefixOf, proj_liftPlay]

private theorem hist_avoidBot_of_last_inl {hu : List (UnfoldState S B)}
    (hhu : hu ∈ (unfoldingArena G cost B p0).Hist)
    {s : S} {c : ∀ r : Fin d, Fin (B r + 1)}
    (hlast : (unfoldingArena G cost B p0).histLast hhu = Sum.inl (s, c)) :
    ∃ πu ∈ (unfoldingArena G cost B p0).Plays, ∃ k : ℕ,
      hu = Arena.prefixOf πu k ∧ ∀ j ≤ k, πu j ≠ Sum.inr () := by
  have hmem := hhu
  rw [Arena.mem_Hist_iff] at hmem
  rcases hmem with ⟨πu, hπu, k, hkeq⟩
  have hlast' : πu k = Sum.inl (s, c) := by
    rw [Arena.histLast_eq_getLast] at hlast
    have h1 : (Arena.prefixOf πu k).getLast (Arena.prefixOf_ne_nil πu k) = Sum.inl (s, c) := by
      simpa [hkeq] using hlast
    rwa [Arena.getLast_prefixOf] at h1
  refine ⟨πu, hπu, k, hkeq, fun j hj hbot => ?_⟩
  have hstay : ∀ m, πu (j + m) = Sum.inr () := by
    intro m
    induction m with
    | zero => simpa using hbot
    | succ m ih =>
      have hedge := (unfoldingArena G cost B p0).mem_Plays_edge hπu (j + m)
      rw [ih] at hedge
      cases hnext : πu (j + m + 1) with
      | inr u => rfl
      | inl p =>
        rw [hnext] at hedge
        exact hedge.elim
  have hk_bot : πu k = Sum.inr () := by
    have := hstay (k - j)
    rwa [Nat.add_sub_of_le hj] at this
  rw [hk_bot] at hlast'
  cases hlast'

private theorem projHist_mem_Hist_of_last_inl (hser : G.IsSerial) {hu : List (UnfoldState S B)}
    (hhu : hu ∈ (unfoldingArena G cost B p0).Hist)
    {s : S} {c : ∀ r : Fin d, Fin (B r + 1)}
    (hlast : (unfoldingArena G cost B p0).histLast hhu = Sum.inl (s, c)) :
    ∃ hmem : projHist G hu ∈ G.Hist, G.histLast hmem = s := by
  classical
  obtain ⟨πu, hπu, k, hkeq, hnobot⟩ := hist_avoidBot_of_last_inl G cost B p0 hhu hlast
  have hlast' : πu k = Sum.inl (s, c) := by
    rw [Arena.histLast_eq_getLast] at hlast
    have h1 : (Arena.prefixOf πu k).getLast (Arena.prefixOf_ne_nil πu k) = Sum.inl (s, c) := by
      simpa [hkeq] using hlast
    rwa [Arena.getLast_prefixOf] at h1
  have hmem : projHist G hu ∈ G.Hist := by
    rw [hkeq]
    let tail : ℕ → S := Nat.rec s fun _ cur => Classical.choose (hser.exists_edge cur)
    have htail : ∀ m, G.edges (tail m) (tail (m + 1)) :=
      fun m => Classical.choose_spec (hser.exists_edge (tail m))
    let π : ℕ → S := fun m =>
      if m ≤ k then unfoldProjState G.init (πu m) else tail (m - k)
    have hπ_play : π ∈ G.Plays := by
      rw [G.mem_Plays_iff]
      refine ⟨?_, fun m => ?_⟩
      · simp only [π, Nat.zero_le, ↓reduceIte]
        rw [(unfoldingArena G cost B p0).mem_Plays_init hπu]; rfl
      · by_cases hm : m < k
        · have h1 : m ≤ k := Nat.le_of_lt hm
          have h2 : m + 1 ≤ k := hm
          simp only [π, h1, h2, ↓reduceIte]
          cases hpm : πu m with
          | inr u => exact (hnobot m h1 hpm).elim
          | inl pm =>
            cases hpm1 : πu (m + 1) with
            | inr u => exact (hnobot (m + 1) h2 hpm1).elim
            | inl pm1 =>
              have hedge := (unfoldingArena G cost B p0).mem_Plays_edge hπu m
              rw [hpm, hpm1] at hedge
              simpa [unfoldProjState] using hedge.1
        · by_cases hmk : m = k
          · subst hmk
            have hnot : ¬ m + 1 ≤ m := by omega
            have hsub : m + 1 - m = 1 := by omega
            simp only [π, le_refl, ↓reduceIte, hnot, hsub, hlast', unfoldProjState]
            simpa [tail] using htail 0
          · have h1 : ¬ m ≤ k := by omega
            have h2 : ¬ m + 1 ≤ k := by omega
            have hsub : m + 1 - k = (m - k) + 1 := by omega
            simp only [π, h1, h2, ↓reduceIte, hsub]
            exact htail (m - k)
    rw [G.mem_Hist_iff]
    refine ⟨π, hπ_play, k, ?_⟩
    rw [projHist_prefixOf]
    exact Arena.prefixOf_eq_iff.mpr fun j hj => by simp [π, hj]
  refine ⟨hmem, ?_⟩
  rw [G.histLast_eq_getLast]
  have h1 : (projHist G (Arena.prefixOf πu k)).getLast
      (by rw [← hkeq]; exact G.hist_ne_nil hmem) = s := by
    simp only [projHist_prefixOf]
    rw [Arena.getLast_prefixOf]
    simp [hlast', unfoldProjState]
  simpa [hkeq] using h1

private noncomputable def stepUnfold (s : S) (c : ∀ r : Fin d, Fin (B r + 1)) (s' : S) :
    UnfoldState S B := by
  classical
  exact if hneg : ∃ r : Fin d, (c r : ℤ) + cost s s' r < 0 then
    Sum.inr ()
  else
    Sum.inl (s', fun r =>
      ⟨(min ((c r : ℤ) + cost s s' r) (B r : ℤ)).toNat, by
        have hle : min ((c r : ℤ) + cost s s' r) (B r : ℤ) ≤ (B r : ℤ) := min_le_right _ _
        exact Nat.lt_succ_of_le (Int.toNat_le.mpr hle)⟩)

private theorem stepUnfold_valid {s s' : S} (c : ∀ r : Fin d, Fin (B r + 1))
    (hedge : G.edges s s') :
    unfoldingEdges G cost B (Sum.inl (s, c)) (stepUnfold cost B s c s') := by
  classical
  dsimp only [stepUnfold]
  split_ifs with hneg
  · exact ⟨s', hedge, hneg⟩
  · refine ⟨hedge, fun r => ?_⟩
    have hnn : 0 ≤ (c r : ℤ) + cost s s' r := by
      by_contra hlt; exact hneg ⟨r, by omega⟩
    have hmnn : 0 ≤ min ((c r : ℤ) + cost s s' r) (B r : ℤ) :=
      le_min hnn (Int.natCast_nonneg (B r))
    exact ⟨hnn, Int.toNat_of_nonneg hmnn⟩

private noncomputable def liftMove (hser : G.IsSerial) {i : P} (σ : G.Strategy i)
    (hu : List (UnfoldState S B)) (hhu : hu ∈ (unfoldingArena G cost B p0).HistOf i) :
    UnfoldState S B :=
  match hlast : (unfoldingArena G cost B p0).histLast
      ((unfoldingArena G cost B p0).mem_Hist_of_mem_HistOf hhu) with
  | Sum.inr () => Sum.inr ()
  | Sum.inl (s, c) =>
      let hproj := projHist_mem_Hist_of_last_inl G cost B p0 hser
        ((unfoldingArena G cost B p0).mem_Hist_of_mem_HistOf hhu) hlast
      have howner : G.owner (G.histLast hproj.1) = i := by
        rw [hproj.2]
        have ho := (unfoldingArena G cost B p0).owner_histLast_of_mem_HistOf hhu
        rw [hlast] at ho
        exact ho
      stepUnfold cost B s c (σ.move (projHist G hu) (G.mk_mem_HistOf hproj.1 howner))

private theorem liftMove_eq_stepUnfold (hser : G.IsSerial) {i : P} (σ : G.Strategy i)
    (hu : List (UnfoldState S B)) (hhu : hu ∈ (unfoldingArena G cost B p0).HistOf i)
    {s : S} {c : ∀ r : Fin d, Fin (B r + 1)}
    (hlast : (unfoldingArena G cost B p0).histLast
      ((unfoldingArena G cost B p0).mem_Hist_of_mem_HistOf hhu) = Sum.inl (s, c))
    (hproj : projHist G hu ∈ G.HistOf i) :
    liftMove G cost B p0 hser σ hu hhu = stepUnfold cost B s c (σ.move (projHist G hu) hproj) := by
  unfold liftMove
  split
  · next heq => rw [hlast] at heq; cases heq
  · next s' c' heq =>
    rw [hlast] at heq
    simp only [Sum.inl.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    rfl

/-- Lift a strategy `σ_i` in `G` to a strategy `σu_i` in `Ĝ`. -/
private noncomputable def liftStrategy (hser : G.IsSerial) {i : P} (σ : G.Strategy i) :
    (unfoldingArena G cost B p0).Strategy i where
  move := liftMove G cost B p0 hser σ
  valid hu hhu := by
    unfold liftMove
    split
    · next heq =>
      have hrewrite : ∀ u : UnfoldState S B, u = Sum.inr () →
          (unfoldingArena G cost B p0).edges u (Sum.inr ()) := by
        rintro _ rfl; trivial
      exact hrewrite _ heq
    · next s c heq =>
      have hproj := projHist_mem_Hist_of_last_inl G cost B p0 hser
        ((unfoldingArena G cost B p0).mem_Hist_of_mem_HistOf hhu) heq
      have howner : G.owner (G.histLast hproj.1) = i := by
        rw [hproj.2]
        have ho := (unfoldingArena G cost B p0).owner_histLast_of_mem_HistOf hhu
        rw [heq] at ho
        exact ho
      have hedge : G.edges s (σ.move (projHist G hu) (G.mk_mem_HistOf hproj.1 howner)) := by
        have hv := σ.valid (projHist G hu) (G.mk_mem_HistOf hproj.1 howner)
        rwa [hproj.2] at hv
      have hvalid := stepUnfold_valid G cost B c hedge
      change (unfoldingArena G cost B p0).edges
        ((unfoldingArena G cost B p0).histLast _) _
      have hrewrite : ∀ u : UnfoldState S B, u = Sum.inl (s, c) →
          (unfoldingArena G cost B p0).edges u
            (stepUnfold cost B s c (σ.move (projHist G hu) (G.mk_mem_HistOf hproj.1 howner))) := by
        rintro _ rfl; exact hvalid
      exact hrewrite _ heq

private noncomputable def projExtract {s : S} {c : ∀ r : Fin d, Fin (B r + 1)}
    (mv : UnfoldState S B) (hval : unfoldingEdges G cost B (Sum.inl (s, c)) mv) : S :=
  match mv, hval with
  | Sum.inl (s', _), _ => s'
  | Sum.inr (), hv => Classical.choose hv

private theorem projExtract_edge {s : S} {c : ∀ r : Fin d, Fin (B r + 1)}
    (mv : UnfoldState S B) (hval : unfoldingEdges G cost B (Sum.inl (s, c)) mv) :
    G.edges s (projExtract G cost B mv hval) := by
  cases mv with
  | inl p => exact hval.1
  | inr u => exact (Classical.choose_spec hval).1

private theorem projExtract_inl {s : S} {c : ∀ r : Fin d, Fin (B r + 1)}
    {s' : S} {c' : ∀ r : Fin d, Fin (B r + 1)}
    (hval : unfoldingEdges G cost B (Sum.inl (s, c)) (Sum.inl (s', c'))) :
    projExtract G cost B (Sum.inl (s', c')) hval = s' := rfl

private theorem projExtract_inr {s : S} {c : ∀ r : Fin d, Fin (B r + 1)}
    (hval : unfoldingEdges G cost B (Sum.inl (s, c)) (Sum.inr ())) :
    ∃ r : Fin d, (c r : ℤ) + cost s (projExtract G cost B (Sum.inr ()) hval) r < 0 :=
  (Classical.choose_spec hval).2

private noncomputable def projSafeMove {i : P}
    (σu : (unfoldingArena G cost B p0).Strategy i) (h : List S) (hh : h ∈ G.HistOf i)
    (hsafe : isSafeHist G cost B h) :
    {s' : S // G.edges (G.histLast (G.mem_Hist_of_mem_HistOf hh)) s'} := by
  let π := Classical.choose hsafe
  have hπ := Classical.choose_spec hsafe
  let k := Classical.choose hπ.2
  have hk : h = Arena.prefixOf π k := Classical.choose_spec hπ.2
  let hu := Arena.prefixOf (liftPlay G cost B π hπ.1) k
  have hhu_hist : hu ∈ (unfoldingArena G cost B p0).Hist :=
    (unfoldingArena G cost B p0).prefixOf_mem_Hist
      (liftPlay_mem_Plays G cost B p0 π hπ.1) k
  have hhu_last : (unfoldingArena G cost B p0).histLast hhu_hist =
      liftPlay G cost B π hπ.1 k :=
    (unfoldingArena G cost B p0).histLast_prefixOf
      (liftPlay_mem_Plays G cost B p0 π hπ.1) k
  have hs_eq : G.histLast (G.mem_Hist_of_mem_HistOf hh) = π k := by
    rw [G.histLast_eq_getLast]
    simp [hk, Arena.getLast_prefixOf]
  have hhu_of : hu ∈ (unfoldingArena G cost B p0).HistOf i :=
    (unfoldingArena G cost B p0).mk_mem_HistOf hhu_hist (by
      rw [hhu_last]
      change G.owner (π k) = i
      rw [← hs_eq]
      exact G.owner_histLast_of_mem_HistOf hh)
  have hval : unfoldingEdges G cost B (liftPlay G cost B π hπ.1 k) (σu.move hu hhu_of) := by
    have hv := σu.valid hu hhu_of
    rwa [hhu_last] at hv
  exact ⟨projExtract G cost B (σu.move hu hhu_of) hval,
    hs_eq.symm ▸ projExtract_edge G cost B (σu.move hu hhu_of) hval⟩

/-- Project a strategy `σu_i` in `Ĝ` back to a strategy `σ_i` in `G`.
Whenever `σu_i` sends a safe history to `⊥`, `σ_i` chooses an energy-depleting successor edge. -/
private noncomputable def projStrategy (hser : G.IsSerial) {i : P}
    (σu : (unfoldingArena G cost B p0).Strategy i) : G.Strategy i where
  move h hh := by
    classical
    exact if hsafe : isSafeHist G cost B h then
      (projSafeMove G cost B p0 σu h hh hsafe).1
    else
      Classical.choose (hser.exists_edge (G.histLast (G.mem_Hist_of_mem_HistOf hh)))
  valid h hh := by
    classical
    split_ifs with hsafe
    · exact (projSafeMove G cost B p0 σu h hh hsafe).2
    · exact Classical.choose_spec (hser.exists_edge _)

private theorem liftStrategy_compatible (hser : G.IsSerial) {i : P} (σ : G.Strategy i)
    {π : ℕ → S} (hπ : π ∈ G.boundedMultiEnergy cost B)
    (hcomp : G.Compatible σ π) :
    (unfoldingArena G cost B p0).Compatible (liftStrategy G cost B p0 hser σ)
      (liftPlay G cost B π hπ) := by
  rw [Arena.compatible_iff]
  refine ⟨liftPlay_mem_Plays G cost B p0 π hπ, fun j hj => ?_⟩
  have hplay := liftPlay_mem_Plays G cost B p0 π hπ
  have hlast : (unfoldingArena G cost B p0).histLast
      ((unfoldingArena G cost B p0).mem_Hist_of_mem_HistOf hj) =
      liftPlay G cost B π hπ j :=
    (unfoldingArena G cost B p0).histLast_prefixOf hplay j
  have hi : G.owner (π j) = i := by
    have ho := (unfoldingArena G cost B p0).owner_histLast_of_mem_HistOf hj
    rw [hlast] at ho
    exact ho
  have hproj_eq : projHist G (Arena.prefixOf (liftPlay G cost B π hπ) j) = Arena.prefixOf π j :=
    projHist_liftPlay_prefixOf G cost B π hπ j
  have hproj_of : projHist G (Arena.prefixOf (liftPlay G cost B π hπ) j) ∈ G.HistOf i := by
    rw [hproj_eq]
    exact G.prefixOf_mem_HistOf hπ.1 hi
  change liftMove G cost B p0 hser σ _ hj = _
  rw [liftMove_eq_stepUnfold G cost B p0 hser σ _ hj hlast hproj_of]
  have hmove_eq : ∀ (h₁ h₂ : List S) (_ : h₁ = h₂) (p₁ : h₁ ∈ G.HistOf i)
      (p₂ : h₂ ∈ G.HistOf i), σ.move h₁ p₁ = σ.move h₂ p₂ := by
    rintro _ _ rfl _ _; rfl
  rw [hmove_eq _ _ hproj_eq hproj_of (G.prefixOf_mem_HistOf hπ.1 hi),
    hcomp.step j (G.prefixOf_mem_HistOf hπ.1 hi)]
  dsimp only [stepUnfold]
  split_ifs with hneg
  · exfalso
    rcases hneg with ⟨r, hr⟩
    rw [Int.toNat_of_nonneg (hπ.2 j r)] at hr
    have hnn := (Arena.playBoundedCost_nonneg_succ_iff cost B π j r).mp (hπ.2 (j + 1) r)
    linarith
  · simp only [liftPlay, Sum.inl.injEq, Prod.mk.injEq, true_and]
    funext r
    apply Fin.ext
    simp only [Int.toNat_of_nonneg (hπ.2 j r), Arena.playBoundedCost_succ]

private theorem projStrategy_move_of_prefixOf (hser : G.IsSerial) {i : P}
    (σu : (unfoldingArena G cost B p0).Strategy i)
    {π : ℕ → S} (hπ : π ∈ G.boundedMultiEnergy cost B) (k : ℕ)
    (hi : G.owner (π k) = i) :
    let hu := Arena.prefixOf (liftPlay G cost B π hπ) k
    let hhu : hu ∈ (unfoldingArena G cost B p0).HistOf i :=
      (unfoldingArena G cost B p0).prefixOf_mem_HistOf
        (liftPlay_mem_Plays G cost B p0 π hπ) (by exact hi)
    match σu.move hu hhu with
    | Sum.inl (s', _) =>
        (projStrategy G cost B p0 hser σu).move (Arena.prefixOf π k)
          (G.prefixOf_mem_HistOf hπ.1 hi) = s'
    | Sum.inr () =>
        ∃ r : Fin d,
          Arena.playBoundedCost cost B π k r +
            cost (π k) ((projStrategy G cost B p0 hser σu).move (Arena.prefixOf π k)
              (G.prefixOf_mem_HistOf hπ.1 hi)) r < 0 := by
  classical
  have hsafe : isSafeHist G cost B (Arena.prefixOf π k) := ⟨π, hπ, k, rfl⟩
  set π' := Classical.choose hsafe
  have hπ' := Classical.choose_spec hsafe
  set k' := Classical.choose hπ'.2
  have hk' : Arena.prefixOf π k = Arena.prefixOf π' k' := Classical.choose_spec hπ'.2
  have hpref_eq : Arena.prefixOf (liftPlay G cost B π' hπ'.1) k' =
      Arena.prefixOf (liftPlay G cost B π hπ) k := by
    have h1 := liftHist_prefixOf G cost B π hπ k
    simpa [liftHist, hsafe] using h1
  have hmove_eq : ∀ (h₁ h₂ : List (UnfoldState S B)) (_ : h₁ = h₂)
      (p₁ : h₁ ∈ (unfoldingArena G cost B p0).HistOf i)
      (p₂ : h₂ ∈ (unfoldingArena G cost B p0).HistOf i),
      σu.move h₁ p₁ = σu.move h₂ p₂ := by
    rintro _ _ rfl _ _; rfl
  have hlen : k' = k := by
    have := congrArg List.length hk'
    simp at this
    exact this.symm
  have hk'_k : Arena.prefixOf π k = Arena.prefixOf π' k := hlen ▸ hk'
  have hπ_eq_k : π k = π' k' := by
    rw [hlen]
    exact Arena.prefixOf_eq_iff.mp hk'_k k le_rfl
  have hcost_eq_k : Arena.playBoundedCost cost B π k = Arena.playBoundedCost cost B π' k' := by
    rw [hlen]
    have hagree := Arena.prefixOf_eq_iff.mp hk'_k
    have haux : ∀ j ≤ k, Arena.playBoundedCost cost B π j =
        Arena.playBoundedCost cost B π' j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        funext r
        rw [Arena.playBoundedCost_succ, Arena.playBoundedCost_succ, ih (by omega),
          hagree j (by omega), hagree (j + 1) hj]
    exact haux k le_rfl
  dsimp only [projStrategy, projSafeMove]
  rw [dite_eq_left_of_eq_true (eq_true hsafe)]
  have hhu'_of : Arena.prefixOf (liftPlay G cost B π' hπ'.1) k' ∈
      (unfoldingArena G cost B p0).HistOf i := by
    rw [hpref_eq]
    exact (unfoldingArena G cost B p0).prefixOf_mem_HistOf
      (liftPlay_mem_Plays G cost B p0 π hπ) hi
  have hσu : σu.move (Arena.prefixOf (liftPlay G cost B π' hπ'.1) k') hhu'_of =
      σu.move (Arena.prefixOf (liftPlay G cost B π hπ) k)
        ((unfoldingArena G cost B p0).prefixOf_mem_HistOf
          (liftPlay_mem_Plays G cost B p0 π hπ) hi) :=
    hmove_eq _ _ hpref_eq hhu'_of _
  have hgen_inl : ∀ {mv : UnfoldState S B} {s' : S} {c' : ∀ r : Fin d, Fin (B r + 1)}
      (_ : mv = Sum.inl (s', c'))
      (hval : unfoldingEdges G cost B (liftPlay G cost B π' hπ'.1 k') mv),
      projExtract G cost B mv hval = s' := by
    rintro _ s' c' rfl hval; rfl
  have hgen_inr : ∀ {mv : UnfoldState S B} (_ : mv = Sum.inr ())
      (hval : unfoldingEdges G cost B (liftPlay G cost B π' hπ'.1 k') mv),
      ∃ r : Fin d, Arena.playBoundedCost cost B π k r +
        cost (π k) (projExtract G cost B mv hval) r < 0 := by
    rintro _ rfl hval
    obtain ⟨r, hr⟩ := projExtract_inr G cost B hval
    refine ⟨r, ?_⟩
    rw [Int.toNat_of_nonneg (hπ'.1.2 k' r)] at hr
    rwa [hπ_eq_k, hcost_eq_k]
  cases hmv : σu.move (Arena.prefixOf (liftPlay G cost B π hπ) k)
      ((unfoldingArena G cost B p0).prefixOf_mem_HistOf
        (liftPlay_mem_Plays G cost B p0 π hπ) hi) with
  | inl p =>
    rcases p with ⟨s', c'⟩
    exact hgen_inl (hσu.trans hmv) _
  | inr u =>
    exact hgen_inr (hσu.trans hmv) _

private theorem projStrategy_compatible (hser : G.IsSerial) {i : P}
    (σu : (unfoldingArena G cost B p0).Strategy i)
    {πu : ℕ → UnfoldState S B} (hπu : πu ∈ (unfoldingArena G cost B p0).Plays)
    (havoid : avoidBot πu) (hcomp : (unfoldingArena G cost B p0).Compatible σu πu) :
    G.Compatible (projStrategy G cost B p0 hser σu)
      (fun k => unfoldProjState G.init (πu k)) := by
  have hmem := (proj_mem_boundedMultiEnergy G cost B p0 hπu havoid).1
  rw [G.compatible_iff]
  refine ⟨hmem.1, fun j hj => ?_⟩
  have hi : G.owner (unfoldProjState G.init (πu j)) = i := by
    have := G.owner_histLast_of_mem_HistOf hj
    rwa [G.histLast_prefixOf hmem.1 j] at this
  have hspec := projStrategy_move_of_prefixOf G cost B p0 hser σu hmem j hi
  have hlpeq : liftPlay G cost B (fun k => unfoldProjState G.init (πu k)) hmem = πu :=
    liftPlay_proj_eq G cost B p0 hπu havoid
  have hσuj : σu.move
      (Arena.prefixOf (liftPlay G cost B (fun k => unfoldProjState G.init (πu k)) hmem) j)
      ((unfoldingArena G cost B p0).prefixOf_mem_HistOf
        (liftPlay_mem_Plays G cost B p0 _ hmem) hi) = πu (j + 1) := by
    have hmove_eq : ∀ (h₁ h₂ : List (UnfoldState S B)) (_ : h₁ = h₂)
        (p₁ : h₁ ∈ (unfoldingArena G cost B p0).HistOf i)
        (p₂ : h₂ ∈ (unfoldingArena G cost B p0).HistOf i),
        σu.move h₁ p₁ = σu.move h₂ p₂ := by
      rintro _ _ rfl _ _; rfl
    have h1 : Arena.prefixOf (liftPlay G cost B (fun k => unfoldProjState G.init (πu k)) hmem) j =
        Arena.prefixOf πu j := by rw [hlpeq]
    have hp2 : Arena.prefixOf πu j ∈ (unfoldingArena G cost B p0).HistOf i :=
      (unfoldingArena G cost B p0).mk_mem_HistOf
        ((unfoldingArena G cost B p0).prefixOf_mem_Hist hπu j) (by
          rw [(unfoldingArena G cost B p0).histLast_prefixOf hπu j]
          cases hpk : πu j with
          | inr u => exact (havoid j hpk).elim
          | inl p => simpa [hpk, unfoldProjState, unfoldingArena] using hi)
    rw [hmove_eq _ _ h1 _ hp2]
    exact hcomp.step j hp2
  cases hpk1 : πu (j + 1) with
  | inr u => exact (havoid (j + 1) hpk1).elim
  | inl p =>
    rcases p with ⟨s', c'⟩
    dsimp only at hspec
    rw [hσuj, hpk1] at hspec
    simpa [unfoldProjState] using hspec

private theorem liftStrategy_compatible_of_proj (hser : G.IsSerial) {i : P}
    (σu : (unfoldingArena G cost B p0).Strategy i)
    {π : ℕ → S} (hπ : π ∈ G.boundedMultiEnergy cost B)
    (hcomp : G.Compatible (projStrategy G cost B p0 hser σu) π) :
    (unfoldingArena G cost B p0).Compatible σu (liftPlay G cost B π hπ) := by
  have hplay := liftPlay_mem_Plays G cost B p0 π hπ
  rw [Arena.compatible_iff]
  refine ⟨hplay, fun j hj => ?_⟩
  have hlast : (unfoldingArena G cost B p0).histLast
      ((unfoldingArena G cost B p0).mem_Hist_of_mem_HistOf hj) =
      liftPlay G cost B π hπ j :=
    (unfoldingArena G cost B p0).histLast_prefixOf hplay j
  have hi : G.owner (π j) = i := by
    have ho := (unfoldingArena G cost B p0).owner_histLast_of_mem_HistOf hj
    rw [hlast] at ho
    exact ho
  have hspec := projStrategy_move_of_prefixOf G cost B p0 hser σu hπ j hi
  have hmove_eq : (projStrategy G cost B p0 hser σu).move (Arena.prefixOf π j)
      (G.prefixOf_mem_HistOf hπ.1 hi) = π (j + 1) :=
    hcomp.step j (G.prefixOf_mem_HistOf hπ.1 hi)
  have hσu_valid := σu.valid (Arena.prefixOf (liftPlay G cost B π hπ) j) hj
  rw [hlast] at hσu_valid
  generalize hmv : σu.move (Arena.prefixOf (liftPlay G cost B π hπ) j) hj = mv at hσu_valid
  have hmv' : σu.move (Arena.prefixOf (liftPlay G cost B π hπ) j)
      ((unfoldingArena G cost B p0).prefixOf_mem_HistOf hplay hi) = mv := hmv
  dsimp only at hspec
  rw [hmv'] at hspec
  cases mv with
  | inr u =>
    rcases hspec with ⟨r, hr⟩
    rw [hmove_eq] at hr
    have hnn := (Arena.playBoundedCost_nonneg_succ_iff cost B π j r).mp (hπ.2 (j + 1) r)
    linarith
  | inl p =>
    rcases p with ⟨s', c'⟩
    have hs' : s' = π (j + 1) := hspec.symm.trans hmove_eq
    subst hs'
    simp only [liftPlay, Sum.inl.injEq, Prod.mk.injEq, true_and]
    funext r
    apply Fin.ext
    have hr := (hσu_valid.2 r).2
    rw [Int.toNat_of_nonneg (hπ.2 j r)] at hr
    have hnn1 := hπ.2 (j + 1) r
    have hsucc := Arena.playBoundedCost_succ cost B π j r
    change (c' r : ℕ) = (Arena.playBoundedCost cost B π (j + 1) r).toNat
    omega

private theorem projStrategy_compatible_of_lift (hser : G.IsSerial) {i : P}
    (σ : G.Strategy i) {πu : ℕ → UnfoldState S B}
    (hπu : πu ∈ (unfoldingArena G cost B p0).Plays) (havoid : avoidBot πu)
    (hcomp : (unfoldingArena G cost B p0).Compatible (liftStrategy G cost B p0 hser σ) πu) :
    G.Compatible σ (fun k => unfoldProjState G.init (πu k)) := by
  have hmem := (proj_mem_boundedMultiEnergy G cost B p0 hπu havoid).1
  rw [G.compatible_iff]
  refine ⟨hmem.1, fun j hj => ?_⟩
  have hi : G.owner (unfoldProjState G.init (πu j)) = i := by
    have := G.owner_histLast_of_mem_HistOf hj
    rwa [G.histLast_prefixOf hmem.1 j] at this
  have hju : Arena.prefixOf πu j ∈ (unfoldingArena G cost B p0).HistOf i :=
    (unfoldingArena G cost B p0).mk_mem_HistOf
      ((unfoldingArena G cost B p0).prefixOf_mem_Hist hπu j) (by
        rw [(unfoldingArena G cost B p0).histLast_prefixOf hπu j]
        cases hpk : πu j with
        | inr u => exact (havoid j hpk).elim
        | inl p => simpa [hpk, unfoldProjState, unfoldingArena] using hi)
  have hmv := hcomp.step j hju
  have hlast : (unfoldingArena G cost B p0).histLast
      ((unfoldingArena G cost B p0).mem_Hist_of_mem_HistOf hju) = πu j :=
    (unfoldingArena G cost B p0).histLast_prefixOf hπu j
  cases hpk : πu j with
  | inr u => exact (havoid j hpk).elim
  | inl p =>
    rcases p with ⟨s, c⟩
    have hlast' : (unfoldingArena G cost B p0).histLast
        ((unfoldingArena G cost B p0).mem_Hist_of_mem_HistOf hju) = Sum.inl (s, c) := by
      rw [hlast, hpk]
    have hproj_eq : projHist G (Arena.prefixOf πu j) =
        Arena.prefixOf (fun k => unfoldProjState G.init (πu k)) j :=
      projHist_prefixOf G B πu j
    have hproj_of : projHist G (Arena.prefixOf πu j) ∈ G.HistOf i := by
      rw [hproj_eq]; exact hj
    change liftMove G cost B p0 hser σ _ hju = _ at hmv
    rw [liftMove_eq_stepUnfold G cost B p0 hser σ _ hju hlast' hproj_of] at hmv
    dsimp only [stepUnfold] at hmv
    split_ifs at hmv with hneg
    · exact (havoid (j + 1) hmv.symm).elim
    · cases hpk1 : πu (j + 1) with
      | inr u => exact (havoid (j + 1) hpk1).elim
      | inl p1 =>
        rcases p1 with ⟨s1, c1⟩
        rw [hpk1] at hmv
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hmv
        have hmove_eq : ∀ (h₁ h₂ : List S) (_ : h₁ = h₂) (p₁ : h₁ ∈ G.HistOf i)
            (p₂ : h₂ ∈ G.HistOf i), σ.move h₁ p₁ = σ.move h₂ p₂ := by
          rintro _ _ rfl _ _; rfl
        rw [← hmove_eq _ _ hproj_eq hproj_of hj]
        simpa [unfoldProjState] using hmv.1

/-- **Proposition 4** (`prop:correctness`, `main.tex:1094-1097`):
For any serial arena `G` with multi-resource costs `cost`, bounds `B`, player objectives `obj`,
and global specification `globalObj`, there exists a solution to the bounded careful cooperative
rational synthesis problem in `G` if and only if there exists a Nash equilibrium in the unfolded
arena `Ĝ` whose outcome satisfies `globalObj ∧ ¬◇⊥`. -/
theorem hasBoundedCarefulSolution_iff_exists_unfolding_nash [DecidableEq P]
    (hser : G.IsSerial) (obj : P → Arena.Objective S) (globalObj : Arena.Objective S) :
    G.HasBoundedCarefulSolution cost B obj globalObj ↔
      ∃ σu : (unfoldingArena G cost B p0).Profile,
        (unfoldingArena G cost B p0).IsNashEquilibrium (fun i => unfoldObj G (obj i)) σu ∧
        (unfoldingArena G cost B p0).outcome
          (unfoldingArena_isSerial G cost B p0 hser) σu ∈ unfoldObj G globalObj := by
  set Gu := unfoldingArena G cost B p0
  have hseru : Gu.IsSerial := unfoldingArena_isSerial G cost B p0 hser
  constructor
  · rintro ⟨σ, π, hπ_out, hπ_en, hπ_glob, hcareful⟩
    let σu : Gu.Profile := fun i => liftStrategy G cost B p0 hser (σ i)
    have hπu_out : Gu.IsOutcome σu (liftPlay G cost B π hπ_en) :=
      (Gu.isOutcome_iff_compatible _ _).mpr
        ⟨liftPlay_mem_Plays G cost B p0 π hπ_en,
          fun i => liftStrategy_compatible G cost B p0 hser (σ i) hπ_en (hπ_out.compatible i)⟩
    have hπu_eq : Gu.outcome hseru σu = liftPlay G cost B π hπ_en :=
      (hπu_out.unique (Gu.isOutcome_outcome hseru σu)).symm
    refine ⟨σu, (Gu.isNashEquilibrium_iff _ _).mpr ⟨liftPlay G cost B π hπ_en, hπu_out, ?_⟩, ?_⟩
    · intro i σu' πu' hπu'_out hπu'_obj
      have havoid' : avoidBot πu' := hπu'_obj.1
      have hproj_en : (fun k => unfoldProjState G.init (πu' k)) ∈ G.boundedMultiEnergy cost B :=
        (proj_mem_boundedMultiEnergy G cost B p0 hπu'_out.mem_Plays havoid').1
      let σ' : G.Strategy i := projStrategy G cost B p0 hser σu'
      have hproj_out : G.IsOutcome (G.updateProfile σ i σ')
          (fun k => unfoldProjState G.init (πu' k)) := by
        rw [G.isOutcome_iff_compatible]
        refine ⟨hproj_en.1, fun j => ?_⟩
        by_cases hji : j = i
        · subst hji
          rw [G.updateProfile_same]
          have hc := hπu'_out.compatible j
          rw [Gu.updateProfile_same] at hc
          exact projStrategy_compatible G cost B p0 hser σu' hπu'_out.mem_Plays havoid' hc
        · rw [G.updateProfile_ne _ hji]
          have hc := hπu'_out.compatible j
          rw [Gu.updateProfile_ne _ hji] at hc
          exact projStrategy_compatible_of_lift G cost B p0 hser (σ j) hπu'_out.mem_Plays havoid' hc
      have hwin_i : π ∈ obj i := hcareful i σ' _ hproj_out hπu'_obj.2 hproj_en
      exact ⟨liftPlay_avoidBot G cost B π hπ_en, by rwa [proj_liftPlay]⟩
    · rw [hπu_eq]
      exact ⟨liftPlay_avoidBot G cost B π hπ_en, by rwa [proj_liftPlay]⟩
  · rintro ⟨σu, hneu_raw, hglobu⟩
    rcases (Gu.isNashEquilibrium_iff _ _).mp hneu_raw with ⟨πu, hπu_out, hneu⟩
    have hπu_eq : πu = Gu.outcome hseru σu := hπu_out.unique (Gu.isOutcome_outcome hseru σu)
    rw [← hπu_eq] at hglobu
    have havoid : avoidBot πu := hglobu.1
    let π := fun k => unfoldProjState G.init (πu k)
    have hπ_en : π ∈ G.boundedMultiEnergy cost B :=
      (proj_mem_boundedMultiEnergy G cost B p0 hπu_out.mem_Plays havoid).1
    let σ : G.Profile := fun i => projStrategy G cost B p0 hser (σu i)
    have hπ_out : G.IsOutcome σ π :=
      (G.isOutcome_iff_compatible _ _).mpr
        ⟨hπ_en.1, fun i => projStrategy_compatible G cost B p0 hser (σu i) hπu_out.mem_Plays havoid
          (hπu_out.compatible i)⟩
    refine ⟨σ, π, hπ_out, hπ_en, hglobu.2, ?_⟩
    intro i σ' π' hπ'_out hπ'_obj hπ'_en
    let σu' : Gu.Strategy i := liftStrategy G cost B p0 hser σ'
    have hπu'_out : Gu.IsOutcome (Gu.updateProfile σu i σu') (liftPlay G cost B π' hπ'_en) := by
      rw [Gu.isOutcome_iff_compatible]
      refine ⟨liftPlay_mem_Plays G cost B p0 π' hπ'_en, fun j => ?_⟩
      by_cases hji : j = i
      · subst hji
        rw [Gu.updateProfile_same]
        have hc := hπ'_out.compatible j
        rw [G.updateProfile_same] at hc
        exact liftStrategy_compatible G cost B p0 hser σ' hπ'_en hc
      · rw [Gu.updateProfile_ne _ hji]
        have hc := hπ'_out.compatible j
        rw [G.updateProfile_ne _ hji] at hc
        exact liftStrategy_compatible_of_proj G cost B p0 hser (σu j) hπ'_en hc
    have hπu'_in : liftPlay G cost B π' hπ'_en ∈ unfoldObj G (obj i) :=
      ⟨liftPlay_avoidBot G cost B π' hπ'_en, by rwa [proj_liftPlay]⟩
    exact (hneu i σu' _ hπu'_out hπu'_in).2

end UnfoldCorrespondence

end Papers.arxiv_2207_09707
