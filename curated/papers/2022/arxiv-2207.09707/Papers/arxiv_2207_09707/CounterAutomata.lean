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

public import Mathlib.Computability.RE
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Relation

/-!
# Multi-Counter Automata (Section 3.1 Definitions)

Formalizes multi-counter automata, guarded transitions, finite runs, and the reachability problem
`(Γ, t)` from Section 3.1 (`main.tex:703-721`), together with the `Primcodable` concrete finite
instance representation `TwoCounterInstance` and `TwoCounterReachable` used in Lemma 1 and
Theorem 3.

## Main definitions

* `Papers.arxiv_2207_09707.CounterGuard`: counter interval guard `[lo, up]` with `lo ∈ ℕ` and
  `up ∈ ℕ ∪ {ω}` (`Option ℕ`).
* `Papers.arxiv_2207_09707.CounterTransition`, `CounterAutomaton`: `n`-counter automata with
  integer transition weights and natural/infinite interval guards.
* `Papers.arxiv_2207_09707.CounterAutomaton.IsFiniteRun`, `CounterAutomaton.Reachable`: finite
  runs and reachability of `(t, (0, ..., 0))` from `(l₀, (0, ..., 0))`.
* `Papers.arxiv_2207_09707.TwoCounterInstance`, `TwoCounterReachable`: `Primcodable` finite
  instances of the 2-counter automaton reachability problem.

## Main results

* `Papers.arxiv_2207_09707.CounterAutomaton.IsFiniteRun.nonneg_of_end_zero`: every counter value
  along a finite run ending at `0` is nonnegative.
* `Papers.arxiv_2207_09707.CounterAutomaton.reachable_iff_reflTransGen`: characterization of
  reachability via reflexive-transitive closure of single transitions.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

/-- A guard `g ∈ ℕ × (ℕ ∪ {ω})` for a single counter (`main.tex:708-710`): `lo = g[lo] ∈ ℕ` and
`up = g[up]`, where `none` represents `ω` (no upper bound) and `some u` represents `u ∈ ℕ`. -/
@[ext]
structure CounterGuard where
  /-- Lower bound `g[lo] ∈ ℕ`. -/
  lo : ℕ
  /-- Upper bound `g[up] ∈ ℕ ∪ {ω}` (`none` denotes `ω`). -/
  up : Option ℕ
  deriving DecidableEq, Repr

/-- A counter value `c ∈ ℤ` satisfies guard `g` iff `g[lo] ≤ c ≤ g[up]`. -/
def CounterGuard.satisfies (g : CounterGuard) (c : ℤ) : Prop :=
  (g.lo : ℤ) ≤ c ∧ ∀ u : ℕ, g.up = some u → c ≤ (u : ℤ)

theorem CounterGuard.satisfies_iff (g : CounterGuard) (c : ℤ) :
    g.satisfies c ↔ (g.lo : ℤ) ≤ c ∧ ∀ u : ℕ, g.up = some u → c ≤ (u : ℤ) :=
  Iff.rfl

theorem CounterGuard.satisfies_none (lo : ℕ) (c : ℤ) :
    (CounterGuard.mk lo none).satisfies c ↔ (lo : ℤ) ≤ c := by
  simp [CounterGuard.satisfies]

theorem CounterGuard.satisfies_some (lo u : ℕ) (c : ℤ) :
    (CounterGuard.mk lo (some u)).satisfies c ↔ (lo : ℤ) ≤ c ∧ c ≤ (u : ℤ) := by
  simp [CounterGuard.satisfies]

theorem CounterGuard.nonneg_of_satisfies {g : CounterGuard} {c : ℤ} (h : g.satisfies c) :
    0 ≤ c :=
  le_trans (Int.natCast_nonneg g.lo) h.1

/-- Equivalence between `CounterGuard` and `ℕ × Option ℕ` for computability encodings. -/
def counterGuardEquiv : CounterGuard ≃ ℕ × Option ℕ where
  toFun g := (g.lo, g.up)
  invFun p := ⟨p.1, p.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by cases p; rfl

instance : Primcodable CounterGuard :=
  Primcodable.ofEquiv (ℕ × Option ℕ) counterGuardEquiv

theorem counterGuardEquiv_apply (g : CounterGuard) :
    counterGuardEquiv g = (g.lo, g.up) := by rfl

/-- A transition `(l, w, g, l')` of an `n`-counter automaton (`main.tex:707-710`). -/
@[ext]
structure CounterTransition (L : Type*) (n : ℕ) where
  /-- Source location `l ∈ L`. -/
  src : L
  /-- Integer counter weight vector `w ∈ ℤ^n`. -/
  weight : Fin n → ℤ
  /-- Counter guard vector `g ∈ (ℕ × (ℕ ∪ {ω}))^n`. -/
  guard : Fin n → CounterGuard
  /-- Target location `l' ∈ L`. -/
  dst : L

/-- An `n`-counter automaton `Γ = (L, δ, l₀)` (`main.tex:704-706`). -/
structure CounterAutomaton (L : Type*) (n : ℕ) where
  /-- Initial location `l₀ ∈ L`. -/
  init : L
  /-- Transition set `δ`. -/
  trans : Set (CounterTransition L n)

namespace CounterAutomaton

variable {L : Type*} {n : ℕ} (Γ : CounterAutomaton L n)

/-- A finite run `(k, μ₁, μ₂)` of `Γ` (`main.tex:712-718`): starts at `(l₀, 0)` and follows a
guarded transition at every step `0 ≤ i < k`. -/
def IsFiniteRun (k : ℕ) (μ₁ : Fin (k + 1) → L) (μ₂ : Fin (k + 1) → Fin n → ℤ) : Prop :=
  μ₁ 0 = Γ.init ∧
  μ₂ 0 = (fun _ => 0) ∧
  ∀ i : Fin k, ∃ tr ∈ Γ.trans,
    tr.src = μ₁ i.castSucc ∧
    tr.dst = μ₁ i.succ ∧
    (∀ r : Fin n, (tr.guard r).satisfies (μ₂ i.castSucc r)) ∧
    (∀ r : Fin n, μ₂ i.succ r = μ₂ i.castSucc r + tr.weight r)

theorem isFiniteRun_iff {k : ℕ} {μ₁ : Fin (k + 1) → L} {μ₂ : Fin (k + 1) → Fin n → ℤ} :
    Γ.IsFiniteRun k μ₁ μ₂ ↔
      μ₁ 0 = Γ.init ∧
      μ₂ 0 = (fun _ => 0) ∧
      ∀ i : Fin k, ∃ tr ∈ Γ.trans,
        tr.src = μ₁ i.castSucc ∧
        tr.dst = μ₁ i.succ ∧
        (∀ r : Fin n, (tr.guard r).satisfies (μ₂ i.castSucc r)) ∧
        (∀ r : Fin n, μ₂ i.succ r = μ₂ i.castSucc r + tr.weight r) :=
  Iff.rfl

/-- Reachability problem `(Γ, t)` (`main.tex:720`): there is a finite run `(k, μ₁, μ₂)` ending in
location `t` with all counters equal to `0`. -/
def Reachable (t : L) : Prop :=
  ∃ k μ₁ μ₂, Γ.IsFiniteRun k μ₁ μ₂ ∧
    μ₁ ⟨k, Nat.lt_succ_self k⟩ = t ∧
    μ₂ ⟨k, Nat.lt_succ_self k⟩ = fun _ => 0

theorem reachable_iff (t : L) :
    Γ.Reachable t ↔
      ∃ k μ₁ μ₂, Γ.IsFiniteRun k μ₁ μ₂ ∧
        μ₁ ⟨k, Nat.lt_succ_self k⟩ = t ∧
        μ₂ ⟨k, Nat.lt_succ_self k⟩ = fun _ => 0 :=
  Iff.rfl

/-- Every intermediate counter value in a finite run ending at counter vector `0` is nonnegative
(since lower guards are natural numbers and the final vector is `0`). -/
theorem IsFiniteRun.nonneg_of_end_zero {k : ℕ} {μ₁ : Fin (k + 1) → L}
    {μ₂ : Fin (k + 1) → Fin n → ℤ} (hrun : Γ.IsFiniteRun k μ₁ μ₂)
    (hend : μ₂ ⟨k, Nat.lt_succ_self k⟩ = fun _ => 0) (j : Fin (k + 1)) (r : Fin n) :
    0 ≤ μ₂ j r := by
  by_cases hlt : j.val < k
  · obtain ⟨tr, _, _, _, hgrd, _⟩ := hrun.2.2 ⟨j.val, hlt⟩
    exact CounterGuard.nonneg_of_satisfies (hgrd r)
  · have hjlt := j.isLt
    have hjv : j.val = k := by omega
    have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjv
    rw [hjeq, hend]

/-- Single-step configuration transition relation of `Γ`. -/
def Step (p q : L × (Fin n → ℤ)) : Prop :=
  ∃ tr ∈ Γ.trans,
    tr.src = p.1 ∧
    tr.dst = q.1 ∧
    (∀ r : Fin n, (tr.guard r).satisfies (p.2 r)) ∧
    (∀ r : Fin n, q.2 r = p.2 r + tr.weight r)

theorem step_iff {p q : L × (Fin n → ℤ)} :
    Γ.Step p q ↔
      ∃ tr ∈ Γ.trans,
        tr.src = p.1 ∧
        tr.dst = q.1 ∧
        (∀ r : Fin n, (tr.guard r).satisfies (p.2 r)) ∧
        (∀ r : Fin n, q.2 r = p.2 r + tr.weight r) :=
  Iff.rfl

/-- Reachability of `(t, 0)` is equivalent to reflexive-transitive reachability under `Γ.Step`. -/
theorem reachable_iff_reflTransGen (t : L) :
    Γ.Reachable t ↔ Relation.ReflTransGen Γ.Step (Γ.init, fun _ => 0) (t, fun _ => 0) := by
  constructor
  · rintro ⟨k, μ₁, μ₂, hrun, ht, hzero⟩
    have haux : ∀ m (hm : m ≤ k),
        Relation.ReflTransGen Γ.Step (Γ.init, fun _ => 0)
          (μ₁ ⟨m, Nat.lt_succ_of_le hm⟩, μ₂ ⟨m, Nat.lt_succ_of_le hm⟩) := by
      intro m hm
      induction m with
      | zero =>
        rw [show (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (k + 1)) = 0 from rfl, hrun.1, hrun.2.1]
      | succ m ih =>
        have hstep := hrun.2.2 ⟨m, hm⟩
        exact (ih (Nat.le_of_succ_le hm)).tail hstep
    simpa [ht, hzero] using haux k le_rfl
  · intro h
    suffices ∀ p, Relation.ReflTransGen Γ.Step (Γ.init, fun _ => 0) p →
        ∃ k μ₁ μ₂, Γ.IsFiniteRun k μ₁ μ₂ ∧
          μ₁ ⟨k, Nat.lt_succ_self k⟩ = p.1 ∧ μ₂ ⟨k, Nat.lt_succ_self k⟩ = p.2 by
      exact this (t, fun _ => 0) h
    intro p hp
    induction hp with
    | refl =>
      refine ⟨0, fun _ => Γ.init, fun _ _ => 0, ⟨rfl, rfl, fun i => Fin.elim0 i⟩, rfl, rfl⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨k, μ₁, μ₂, hrun, hb1, hb2⟩
      refine ⟨k + 1,
        fun j => if h : j.val ≤ k then μ₁ ⟨j.val, Nat.lt_succ_of_le h⟩ else c.1,
        fun j => if h : j.val ≤ k then μ₂ ⟨j.val, Nat.lt_succ_of_le h⟩ else c.2,
        ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · simp [hrun.1]
      · simp [hrun.2.1]
      · intro i
        by_cases hik : i.val < k
        · have h1 : i.val ≤ k := Nat.le_of_lt hik
          have h2 : i.val + 1 ≤ k := hik
          simpa [h1, h2] using hrun.2.2 ⟨i.val, hik⟩
        · have hi_eq : i.val = k := by omega
          have h2 : ¬ (i.val + 1 ≤ k) := by omega
          rcases hbc with ⟨tr, htr, hsrc, hdst, hgrd, hw⟩
          refine ⟨tr, htr, ?_, ?_, ?_, ?_⟩
          · simp [hi_eq, hb1, hsrc]
          · simp [h2, hdst]
          · intro r; simpa [hi_eq, hb2] using hgrd r
          · intro r; simpa [h2, hi_eq, hb2] using hw r
      · simp
      · simp

end CounterAutomaton

/-! ### Concrete finite 2-counter automaton instances (`Primcodable`) -/

/-- A concrete transition of a finite 2-counter automaton on natural-numbered locations. -/
@[ext]
structure TwoCounterTrans where
  /-- Source location index. -/
  src : ℕ
  /-- Weight on counter 0. -/
  w0 : ℤ
  /-- Weight on counter 1. -/
  w1 : ℤ
  /-- Guard on counter 0. -/
  g0 : CounterGuard
  /-- Guard on counter 1. -/
  g1 : CounterGuard
  /-- Target location index. -/
  dst : ℕ
  deriving DecidableEq, Repr

/-- Equivalence encoding `TwoCounterTrans` as nested products of `Primcodable` types. -/
def twoCounterTransEquiv :
    TwoCounterTrans ≃ (ℕ × ℤ × ℤ) × (CounterGuard × CounterGuard × ℕ) where
  toFun t := ((t.src, t.w0, t.w1), (t.g0, t.g1, t.dst))
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩; rfl

instance : Primcodable TwoCounterTrans :=
  Primcodable.ofEquiv _ twoCounterTransEquiv

theorem twoCounterTransEquiv_apply (t : TwoCounterTrans) :
    twoCounterTransEquiv t = ((t.src, t.w0, t.w1), (t.g0, t.g1, t.dst)) := by rfl

/-- A concrete finite instance `(Γ, t)` of the 2-counter automaton reachability problem with
location set `Fin (numLocs + 1)`. -/
@[ext]
structure TwoCounterInstance where
  /-- Maximum location index (locations are `Fin (numLocs + 1)`). -/
  numLocs : ℕ
  /-- Initial location index `l₀`. -/
  init : ℕ
  /-- Target location index `t`. -/
  target : ℕ
  /-- Finite list of transitions `δ`. -/
  trans : List TwoCounterTrans
  deriving DecidableEq, Repr

/-- Equivalence encoding `TwoCounterInstance` as nested products of `Primcodable` types. -/
def twoCounterInstanceEquiv : TwoCounterInstance ≃ (ℕ × ℕ) × (ℕ × List TwoCounterTrans) where
  toFun inst := ((inst.numLocs, inst.init), (inst.target, inst.trans))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv inst := by cases inst; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

instance : Primcodable TwoCounterInstance :=
  Primcodable.ofEquiv _ twoCounterInstanceEquiv

theorem twoCounterInstanceEquiv_apply (inst : TwoCounterInstance) :
    twoCounterInstanceEquiv inst = ((inst.numLocs, inst.init), (inst.target, inst.trans)) := by rfl

/-- Well-formedness of a concrete 2-counter automaton instance: initial, target, and all transition
endpoints lie in `Fin (numLocs + 1)`. -/
def TwoCounterInstance.WellFormed (inst : TwoCounterInstance) : Prop :=
  inst.init ≤ inst.numLocs ∧
  inst.target ≤ inst.numLocs ∧
  ∀ t ∈ inst.trans, t.src ≤ inst.numLocs ∧ t.dst ≤ inst.numLocs

theorem TwoCounterInstance.wellFormed_iff (inst : TwoCounterInstance) :
    inst.WellFormed ↔
      inst.init ≤ inst.numLocs ∧
      inst.target ≤ inst.numLocs ∧
      ∀ t ∈ inst.trans, t.src ≤ inst.numLocs ∧ t.dst ≤ inst.numLocs :=
  Iff.rfl

/-- Semantic 2-counter automaton associated to a `TwoCounterInstance` on
`Fin (inst.numLocs + 1)`. -/
def TwoCounterInstance.toAutomaton (inst : TwoCounterInstance) :
    CounterAutomaton (Fin (inst.numLocs + 1)) 2 where
  init := ⟨inst.init % (inst.numLocs + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  trans := { tr | ∃ t ∈ inst.trans,
    tr.src.val = t.src ∧ tr.dst.val = t.dst ∧
    tr.weight 0 = t.w0 ∧ tr.weight 1 = t.w1 ∧
    tr.guard 0 = t.g0 ∧ tr.guard 1 = t.g1 }

theorem TwoCounterInstance.toAutomaton_init_val (inst : TwoCounterInstance) :
    inst.toAutomaton.init.val = inst.init % (inst.numLocs + 1) := by rfl

theorem TwoCounterInstance.mem_toAutomaton_trans_iff (inst : TwoCounterInstance)
    (tr : CounterTransition (Fin (inst.numLocs + 1)) 2) :
    tr ∈ inst.toAutomaton.trans ↔ ∃ t ∈ inst.trans,
      tr.src.val = t.src ∧ tr.dst.val = t.dst ∧
      tr.weight 0 = t.w0 ∧ tr.weight 1 = t.w1 ∧
      tr.guard 0 = t.g0 ∧ tr.guard 1 = t.g1 :=
  Iff.rfl

/-- Target location of `inst` inside `Fin (inst.numLocs + 1)`. -/
def TwoCounterInstance.targetLoc (inst : TwoCounterInstance) : Fin (inst.numLocs + 1) :=
  ⟨inst.target % (inst.numLocs + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem TwoCounterInstance.targetLoc_val (inst : TwoCounterInstance) :
    inst.targetLoc.val = inst.target % (inst.numLocs + 1) := by rfl

/-- The reachability problem predicate for finite 2-counter automata (`main.tex:720, 726-728`). -/
def TwoCounterReachable (inst : TwoCounterInstance) : Prop :=
  inst.WellFormed ∧ inst.toAutomaton.Reachable inst.targetLoc

theorem twoCounterReachable_iff (inst : TwoCounterInstance) :
    TwoCounterReachable inst ↔ inst.WellFormed ∧ inst.toAutomaton.Reachable inst.targetLoc :=
  Iff.rfl

end Papers.arxiv_2207_09707
