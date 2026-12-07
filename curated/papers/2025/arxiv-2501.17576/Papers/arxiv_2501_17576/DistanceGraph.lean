module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Bouyer, B Srivathsan, Vaishnavi
   Vishwanath, "Model-checking real-time systems: revisiting the alternating automaton route",
   arXiv:2501.17576, https://arxiv.org/abs/2501.17576. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.WithBot
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Distance Graphs, Difference Bound Matrices, and Negative Cycles (`lem:nvecycle`)

This module develops the theory of distance graphs / Difference Bound Matrices (DBMs) used in
Sections 4–5 and Appendices B–C of Patricia Bouyer, B Srivathsan, and Vaishnavi Vishwanath,
*"Model-checking real-time systems: revisiting the alternating automaton route"*
(`arXiv:2501.17576`).

## Main definitions

* `Strictness`, `Bound`: DBM weights `(≤, c)`, `(<, c)` (`c ∈ ℤ`), and `(<, ∞)` with their total
  order and additive monoid structure.
* `DistGraph V`: distance graph over vertices `Option V` (`none` is the zero reference clock `0`,
  `some x` is variable `x`); an edge `x → y` with weight `b` represents `v(y) - v(x) ⋖ b`.
* `DistGraph.canonicalize`, `DistGraph.inter`.

## Main results

* `exists_potential_of_no_neg_real_cycle`: general Bellman–Ford potential theorem for finite
  real-weighted graphs without negative simple cycles.
* `DistGraph.hasNegCycle_iff_semantics_empty` (**Lemma C.5 / `lem:nvecycle`**,
  `main.tex:1619-1621`): a finite distance graph `G` has a negative cycle iff `⟦G⟧ = ∅`.
* `DistGraph.canonicalize_semantics`, `DistGraph.canonicalize_isCanonical`: canonicalization
  preserves semantics and enforces diagonal `0` and the triangle inequality.
-/

public section

namespace Papers.arxiv_2501_17576

/-! ### DBM Weights (`Strictness` and `Bound`) -/

/-- Strictness of a difference constraint: strict (`<`) or non-strict (`≤`). -/
inductive Strictness : Type
  /-- Strict inequality `<`. -/
  | lt
  /-- Non-strict inequality `≤`. -/
  | le
  deriving DecidableEq, Repr

namespace Strictness

/-- Combine strictnesses under addition: `≤ + ≤ = ≤`, and `<` absorbs. -/
def add : Strictness → Strictness → Strictness
  | .le, .le => .le
  | _, _ => .lt

/-- Dual strictness used when negating an inequality (`≤ ↔ <`). -/
def dual : Strictness → Strictness
  | .le => .lt
  | .lt => .le

/-- Integer encoding `lt ↦ 0`, `le ↦ 1` for ordering strictnesses. -/
def toNat : Strictness → ℕ
  | .lt => 0
  | .le => 1

theorem add_comm (s₁ s₂ : Strictness) : s₁.add s₂ = s₂.add s₁ := by
  cases s₁ <;> cases s₂ <;> rfl

theorem add_assoc (s₁ s₂ s₃ : Strictness) : (s₁.add s₂).add s₃ = s₁.add (s₂.add s₃) := by
  cases s₁ <;> cases s₂ <;> cases s₃ <;> rfl

@[simp]
theorem le_add (s : Strictness) : Strictness.le.add s = s := by
  cases s <;> rfl

@[simp]
theorem add_le (s : Strictness) : s.add Strictness.le = s := by
  cases s <;> rfl

@[simp]
theorem lt_add (s : Strictness) : Strictness.lt.add s = .lt := by
  cases s <;> rfl

@[simp]
theorem add_lt (s : Strictness) : s.add Strictness.lt = .lt := by
  cases s <;> rfl

@[simp]
theorem dual_dual (s : Strictness) : s.dual.dual = s := by
  cases s <;> rfl

@[simp]
theorem toNat_lt : Strictness.lt.toNat = 0 := by rfl

@[simp]
theorem toNat_le : Strictness.le.toNat = 1 := by rfl

end Strictness

/-- A DBM edge weight: either a finite bound `(⋖, c)` (`c ∈ ℤ`) or `(<, ∞)`. -/
inductive Bound : Type
  /-- Finite bound `(s, c)`. -/
  | finite (s : Strictness) (c : ℤ)
  /-- Unconstrained bound `(<, ∞)`. -/
  | infty
  deriving DecidableEq, Repr

namespace Bound

/-- Non-strict finite bound `(≤, c)`. -/
def le_ (c : ℤ) : Bound := .finite .le c

/-- Strict finite bound `(<, c)`. -/
def lt_ (c : ℤ) : Bound := .finite .lt c

/-- Decidable total order on `Bound`: `(<, c) < (≤, c) < (<, c+1)` and finite `< ∞`. -/
def leRel : Bound → Bound → Prop
  | .finite s₁ c₁, .finite s₂ c₂ => c₁ < c₂ ∨ (c₁ = c₂ ∧ s₁.toNat ≤ s₂.toNat)
  | .finite _ _, .infty => True
  | .infty, .finite _ _ => False
  | .infty, .infty => True

/-- Strict order on `Bound`. -/
def ltRel : Bound → Bound → Prop
  | .finite s₁ c₁, .finite s₂ c₂ => c₁ < c₂ ∨ (c₁ = c₂ ∧ s₁.toNat < s₂.toNat)
  | .finite _ _, .infty => True
  | .infty, _ => False

instance instLE : LE Bound := ⟨leRel⟩

instance instLT : LT Bound := ⟨ltRel⟩

theorem finite_le_finite_iff (s₁ s₂ : Strictness) (c₁ c₂ : ℤ) :
    Bound.finite s₁ c₁ ≤ Bound.finite s₂ c₂ ↔ c₁ < c₂ ∨ (c₁ = c₂ ∧ s₁.toNat ≤ s₂.toNat) := by
  rfl

theorem finite_lt_finite_iff (s₁ s₂ : Strictness) (c₁ c₂ : ℤ) :
    Bound.finite s₁ c₁ < Bound.finite s₂ c₂ ↔ c₁ < c₂ ∨ (c₁ = c₂ ∧ s₁.toNat < s₂.toNat) := by
  rfl

theorem le_infty (a : Bound) : a ≤ .infty := by
  cases a <;> trivial

theorem not_infty_le_finite (s : Strictness) (c : ℤ) : ¬ (Bound.infty ≤ Bound.finite s c) := by
  intro h; exact h

theorem finite_lt_infty (s : Strictness) (c : ℤ) : Bound.finite s c < .infty := by
  trivial

theorem not_infty_lt (a : Bound) : ¬ (Bound.infty < a) := by
  cases a <;> intro h <;> exact h

instance instDecidableLE : DecidableRel (· ≤ · : Bound → Bound → Prop)
  | .finite s₁ c₁, .finite s₂ c₂ =>
      decidable_of_iff _ (finite_le_finite_iff s₁ s₂ c₁ c₂).symm
  | .finite _ _, .infty => isTrue (le_infty _)
  | .infty, .finite s c => isFalse (not_infty_le_finite s c)
  | .infty, .infty => isTrue (le_infty _)

instance instDecidableLT : DecidableRel (· < · : Bound → Bound → Prop)
  | .finite s₁ c₁, .finite s₂ c₂ =>
      decidable_of_iff _ (finite_lt_finite_iff s₁ s₂ c₁ c₂).symm
  | .finite s c, .infty => isTrue (finite_lt_infty s c)
  | .infty, a => isFalse (not_infty_lt a)

instance instLinearOrder : LinearOrder Bound where
  le := leRel
  lt := ltRel
  le_refl a := by
    cases a with
    | finite s c => exact Or.inr ⟨rfl, le_rfl⟩
    | infty => trivial
  le_trans a b c hab hbc := by
    cases a with
    | infty =>
      cases b with
      | finite _ _ => exact False.elim hab
      | infty => exact hbc
    | finite s₁ c₁ =>
      cases c with
      | infty => trivial
      | finite s₃ c₃ =>
        cases b with
        | infty => exact False.elim hbc
        | finite s₂ c₂ =>
          rcases hab with h1 | ⟨rfl, h1⟩ <;> rcases hbc with h2 | ⟨rfl, h2⟩
          · exact Or.inl (lt_trans h1 h2)
          · exact Or.inl h1
          · exact Or.inl h2
          · exact Or.inr ⟨rfl, le_trans h1 h2⟩
  lt_iff_le_not_ge a b := by
    cases a with
    | infty =>
      cases b with
      | infty => simp [leRel, ltRel]
      | finite _ _ => simp [leRel, ltRel]
    | finite s₁ c₁ =>
      cases b with
      | infty => simp [leRel, ltRel]
      | finite s₂ c₂ =>
        change (c₁ < c₂ ∨ (c₁ = c₂ ∧ s₁.toNat < s₂.toNat)) ↔
          (c₁ < c₂ ∨ (c₁ = c₂ ∧ s₁.toNat ≤ s₂.toNat)) ∧
          ¬ (c₂ < c₁ ∨ (c₂ = c₁ ∧ s₂.toNat ≤ s₁.toNat))
        constructor
        · rintro (h | ⟨rfl, h⟩)
          · exact ⟨Or.inl h, by rintro (h' | ⟨h', _⟩) <;> omega⟩
          · exact ⟨Or.inr ⟨rfl, le_of_lt h⟩, by rintro (h' | ⟨_, h'⟩) <;> omega⟩
        · rintro ⟨h1 | ⟨rfl, h1⟩, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨rfl, lt_of_le_of_ne h1 fun heq ↦ h2 (Or.inr ⟨rfl, le_of_eq heq.symm⟩)⟩
  le_antisymm a b hab hba := by
    cases a with
    | infty =>
      cases b with
      | infty => rfl
      | finite _ _ => exact False.elim hab
    | finite s₁ c₁ =>
      cases b with
      | infty => exact False.elim hba
      | finite s₂ c₂ =>
        have hc : c₁ = c₂ := by
          rcases hab with h1 | ⟨h1, _⟩ <;> rcases hba with h2 | ⟨h2, _⟩ <;> omega
        subst hc
        have hs : s₁.toNat = s₂.toNat := by
          rcases hab with h1 | ⟨_, h1⟩ <;> rcases hba with h2 | ⟨_, h2⟩ <;> omega
        have hsEq : s₁ = s₂ := by cases s₁ <;> cases s₂ <;> simp at hs ⊢
        subst hsEq; rfl
  le_total a b := by
    cases a with
    | infty =>
      cases b with
      | infty => exact Or.inl trivial
      | finite _ _ => exact Or.inr trivial
    | finite s₁ c₁ =>
      cases b with
      | infty => exact Or.inl trivial
      | finite s₂ c₂ =>
        rcases lt_trichotomy c₁ c₂ with h | rfl | h
        · exact Or.inl (Or.inl h)
        · rcases le_total s₁.toNat s₂.toNat with hs | hs
          · exact Or.inl (Or.inr ⟨rfl, hs⟩)
          · exact Or.inr (Or.inr ⟨rfl, hs⟩)
        · exact Or.inr (Or.inl h)
  toDecidableLE := instDecidableLE
  toDecidableLT := instDecidableLT
  toDecidableEq := inferInstance

instance instOrderTop : OrderTop Bound where
  top := .infty
  le_top := le_infty

/-- Addition of DBM weights (`∞` absorbs). -/
def add : Bound → Bound → Bound
  | .finite s₁ c₁, .finite s₂ c₂ => .finite (s₁.add s₂) (c₁ + c₂)
  | _, _ => .infty

instance instZero : Zero Bound := ⟨.finite .le 0⟩

instance instAdd : Add Bound := ⟨Bound.add⟩

instance instAddCommMonoid : AddCommMonoid Bound where
  add_assoc a b c := by
    cases a with
    | infty => cases b <;> cases c <;> rfl
    | finite s₁ c₁ =>
      cases b with
      | infty => cases c <;> rfl
      | finite s₂ c₂ =>
        cases c with
        | infty => rfl
        | finite s₃ c₃ =>
          change Bound.finite ((s₁.add s₂).add s₃) (c₁ + c₂ + c₃) =
            Bound.finite (s₁.add (s₂.add s₃)) (c₁ + (c₂ + c₃))
          rw [Strictness.add_assoc, _root_.add_assoc]
  zero_add a := by
    cases a with
    | infty => rfl
    | finite s c =>
      change Bound.finite (Strictness.le.add s) (0 + c) = Bound.finite s c
      rw [Strictness.le_add, _root_.zero_add]
  add_zero a := by
    cases a with
    | infty => rfl
    | finite s c =>
      change Bound.finite (s.add Strictness.le) (c + 0) = Bound.finite s c
      rw [Strictness.add_le, _root_.add_zero]
  add_comm a b := by
    cases a with
    | infty => cases b <;> rfl
    | finite s₁ c₁ =>
      cases b with
      | infty => rfl
      | finite s₂ c₂ =>
        change Bound.finite (s₁.add s₂) (c₁ + c₂) = Bound.finite (s₂.add s₁) (c₂ + c₁)
        rw [Strictness.add_comm, _root_.add_comm]
  nsmul := nsmulRec

@[simp]
theorem zero_eq : (0 : Bound) = .finite .le 0 := by rfl

@[simp]
theorem top_eq : (⊤ : Bound) = .infty := by rfl

@[simp]
theorem finite_add_finite (s₁ s₂ : Strictness) (c₁ c₂ : ℤ) :
    Bound.finite s₁ c₁ + Bound.finite s₂ c₂ = Bound.finite (s₁.add s₂) (c₁ + c₂) := by rfl

@[simp]
theorem infty_add (b : Bound) : Bound.infty + b = Bound.infty := by
  cases b <;> rfl

@[simp]
theorem add_infty (b : Bound) : b + Bound.infty = Bound.infty := by
  cases b <;> rfl

theorem add_le_add {a₁ a₂ b₁ b₂ : Bound} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁ + b₁ ≤ a₂ + b₂ := by
  cases a₁ with
  | infty =>
    cases a₂ with
    | infty => exact le_infty _
    | finite _ _ => exact False.elim (not_infty_le_finite _ _ ha)
  | finite s₁ c₁ =>
    cases a₂ with
    | infty => exact le_infty _
    | finite s₂ c₂ =>
      cases b₁ with
      | infty =>
        cases b₂ with
        | infty => exact le_infty _
        | finite _ _ => exact False.elim (not_infty_le_finite _ _ hb)
      | finite t₁ d₁ =>
        cases b₂ with
        | infty => exact le_infty _
        | finite t₂ d₂ =>
          rw [finite_le_finite_iff] at ha hb
          rw [finite_add_finite, finite_add_finite, finite_le_finite_iff]
          rcases ha with h1 | ⟨rfl, h1⟩ <;> rcases hb with h2 | ⟨rfl, h2⟩
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · right
            refine ⟨rfl, ?_⟩
            cases s₁ <;> cases s₂ <;> cases t₁ <;> cases t₂ <;> simp at h1 h2 ⊢

/-- Satisfaction of a DBM bound `b` by a real value `r`. -/
def Sat : Bound → ℝ → Prop
  | .finite .le c, r => r ≤ (c : ℝ)
  | .finite .lt c, r => r < (c : ℝ)
  | .infty, _ => True

@[simp]
theorem sat_finite_le (c : ℤ) (r : ℝ) : (Bound.finite .le c).Sat r ↔ r ≤ (c : ℝ) := by rfl

@[simp]
theorem sat_finite_lt (c : ℤ) (r : ℝ) : (Bound.finite .lt c).Sat r ↔ r < (c : ℝ) := by rfl

@[simp]
theorem sat_infty (r : ℝ) : Bound.infty.Sat r := by trivial

theorem sat_zero_iff (r : ℝ) : (0 : Bound).Sat r ↔ r ≤ 0 := by
  simp [zero_eq, sat_finite_le]

theorem sat_mono {b₁ b₂ : Bound} (h : b₁ ≤ b₂) {r : ℝ} (hr : b₁.Sat r) : b₂.Sat r := by
  cases b₁ with
  | infty =>
    cases b₂ with
    | infty => trivial
    | finite _ _ => exact False.elim (not_infty_le_finite _ _ h)
  | finite s₁ c₁ =>
    cases b₂ with
    | infty => trivial
    | finite s₂ c₂ =>
      rw [finite_le_finite_iff] at h
      cases s₁ <;> cases s₂ <;> simp only [Sat, Strictness.toNat_lt, Strictness.toNat_le] at hr h ⊢
      · rcases h with hlt | ⟨rfl, _⟩
        · exact lt_trans hr (Int.cast_lt.2 hlt)
        · exact hr
      · rcases h with hlt | ⟨rfl, _⟩
        · exact le_of_lt (lt_trans hr (Int.cast_lt.2 hlt))
        · exact le_of_lt hr
      · rcases h with hlt | ⟨_, hle⟩
        · exact lt_of_le_of_lt hr (Int.cast_lt.2 hlt)
        · omega
      · rcases h with hlt | ⟨rfl, _⟩
        · exact le_trans hr (le_of_lt (Int.cast_lt.2 hlt))
        · exact hr

theorem sat_add {b₁ b₂ : Bound} {r₁ r₂ : ℝ} (h₁ : b₁.Sat r₁) (h₂ : b₂.Sat r₂) :
    (b₁ + b₂).Sat (r₁ + r₂) := by
  cases b₁ with
  | infty => simp
  | finite s₁ c₁ =>
    cases b₂ with
    | infty => simp
    | finite s₂ c₂ =>
      cases s₁ <;> cases s₂ <;>
        simp only [finite_add_finite, Strictness.le_add, Strictness.lt_add, Strictness.add_lt,
          Sat, Int.cast_add] at h₁ h₂ ⊢ <;>
        linarith

theorem not_sat_zero_of_lt_zero {b : Bound} (hb : b < 0) : ¬ b.Sat 0 := by
  cases b with
  | infty => exact False.elim hb
  | finite s c =>
    rw [zero_eq, finite_lt_finite_iff] at hb
    cases s with
    | le =>
      simp only [Sat, not_le, Strictness.toNat_le, lt_self_iff_false, and_false, or_false] at hb ⊢
      exact_mod_cast hb
    | lt =>
      simp only [Sat, not_lt, Strictness.toNat_lt, Strictness.toNat_le] at hb ⊢
      rcases hb with hlt | ⟨rfl, _⟩
      · exact_mod_cast le_of_lt hlt
      · norm_num

/-- Negation of a finite bound constraint: `¬ (r ⋖ c) ↔ (-r ⋖' -c)`. -/
theorem neg_dual_sat_iff (s : Strictness) (c : ℤ) (r : ℝ) :
    ¬ (Bound.finite s c).Sat r ↔ (Bound.finite s.dual (-c)).Sat (-r) := by
  cases s <;> simp only [Strictness.dual, Sat, Int.cast_neg]
  · exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem lt_zero_iff_finite (b : Bound) :
    b < 0 ↔ (∃ c : ℤ, c < 0 ∧ b = .finite .le c) ∨ (∃ c : ℤ, c ≤ 0 ∧ b = .finite .lt c) := by
  cases b with
  | infty =>
    constructor
    · intro h; exact False.elim h
    · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
  | finite s c =>
    rw [zero_eq, finite_lt_finite_iff]
    cases s with
    | lt =>
      simp only [Strictness.toNat_lt, Strictness.toNat_le]
      constructor
      · rintro (h | ⟨rfl, _⟩)
        · exact Or.inr ⟨c, le_of_lt h, rfl⟩
        · exact Or.inr ⟨0, le_rfl, rfl⟩
      · rintro (⟨_, _, h⟩ | ⟨c', hc', h⟩)
        · cases h
        · injection h with _ hcEq
          subst hcEq
          rcases lt_or_eq_of_le hc' with hlt | rfl
          · exact Or.inl hlt
          · exact Or.inr ⟨rfl, Nat.zero_lt_one⟩
    | le =>
      simp only [Strictness.toNat_le, lt_self_iff_false, and_false, or_false]
      constructor
      · intro h
        exact Or.inl ⟨c, h, rfl⟩
      · rintro (⟨c', hc', h⟩ | ⟨_, _, h⟩)
        · injection h with _ hcEq
          subst hcEq
          exact hc'
        · cases h

/-- Perturb a DBM weight to a real weight in `WithTop ℝ` by shifting strict bounds down by `ε`. -/
def toRealWithEps (ε : ℝ) : Bound → WithTop ℝ
  | .finite .le c => WithTop.some (c : ℝ)
  | .finite .lt c => WithTop.some ((c : ℝ) - ε)
  | .infty => ⊤

@[simp]
theorem toRealWithEps_finite_le (ε : ℝ) (c : ℤ) :
    (Bound.finite .le c).toRealWithEps ε = WithTop.some (c : ℝ) := by rfl

@[simp]
theorem toRealWithEps_finite_lt (ε : ℝ) (c : ℤ) :
    (Bound.finite .lt c).toRealWithEps ε = WithTop.some ((c : ℝ) - ε) := by rfl

@[simp]
theorem toRealWithEps_infty (ε : ℝ) :
    Bound.infty.toRealWithEps ε = ⊤ := by rfl

end Bound

/-! ### General Real-Weighted Shortest-Path Potential Theorem -/

section RealPotential

variable {U : Type*}

/-- Weight of a nonempty walk `u → ms → v` in a `WithTop ℝ`-weighted graph. -/
def realWalkWeight (W : U → U → WithTop ℝ) : U → List U → U → WithTop ℝ
  | u, [], v => W u v
  | u, x :: xs, v => W u x + realWalkWeight W x xs v

@[simp]
theorem realWalkWeight_nil (W : U → U → WithTop ℝ) (u v : U) :
    realWalkWeight W u [] v = W u v := by rfl

@[simp]
theorem realWalkWeight_cons (W : U → U → WithTop ℝ) (u x : U) (xs : List U) (v : U) :
    realWalkWeight W u (x :: xs) v = W u x + realWalkWeight W x xs v := by rfl

theorem realWalkWeight_append (W : U → U → WithTop ℝ) (u x v : U) (ms₁ ms₂ : List U) :
    realWalkWeight W u (ms₁ ++ x :: ms₂) v =
      realWalkWeight W u ms₁ x + realWalkWeight W x ms₂ v := by
  induction ms₁ generalizing u with
  | nil => simp
  | cons y ys ih => simp [ih, add_assoc]

private theorem list_split_dup {α : Type*} (l : List α) (h : ¬ l.Nodup) :
    ∃ pre x mid post, l = pre ++ x :: (mid ++ x :: post) := by
  induction l with
  | nil => exact absurd List.nodup_nil h
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    by_cases ha : a ∈ rest
    · rcases List.append_of_mem ha with ⟨mid, post, rfl⟩
      exact ⟨[], a, mid, post, rfl⟩
    · have hrest : ¬ rest.Nodup := fun hr ↦ h ⟨ha, hr⟩
      rcases ih hrest with ⟨pre, x, mid, post, rfl⟩
      exact ⟨a :: pre, x, mid, post, rfl⟩

/-- If every simple cycle `(u :: ms).Nodup` has weight `≥ 0`, then every closed walk has
weight `≥ 0`. -/
theorem realWalkWeight_nonneg_of_simple (W : U → U → WithTop ℝ)
    (hsimple : ∀ u ms, (u :: ms).Nodup → (0 : WithTop ℝ) ≤ realWalkWeight W u ms u) :
    ∀ u ms, (0 : WithTop ℝ) ≤ realWalkWeight W u ms u := by
  intro u ms
  induction hlen : ms.length using Nat.strong_induction_on generalizing u ms with
  | ind n ih =>
    by_cases hnd : (u :: ms).Nodup
    · exact hsimple u ms hnd
    · rcases list_split_dup (u :: ms) hnd with ⟨pre, x, mid, post, hEq⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        rw [realWalkWeight_append]
        have h1 : (0 : WithTop ℝ) ≤ realWalkWeight W u mid u :=
          ih mid.length (by simp [← hlen]) u mid rfl
        have h2 : (0 : WithTop ℝ) ≤ realWalkWeight W u post u :=
          ih post.length (by simp [← hlen]; omega) u post rfl
        simpa using add_le_add h1 h2
      | cons a pre' =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        rw [realWalkWeight_append, realWalkWeight_append]
        have hmid : (0 : WithTop ℝ) ≤ realWalkWeight W x mid x :=
          ih mid.length (by simp [← hlen]; omega) x mid rfl
        have hshort : (0 : WithTop ℝ) ≤ realWalkWeight W u (pre' ++ x :: post) u :=
          ih (pre' ++ x :: post).length (by simp [← hlen]; omega) u (pre' ++ x :: post) rfl
        rw [realWalkWeight_append] at hshort
        have hsum : (0 : WithTop ℝ) ≤
            (realWalkWeight W u pre' x + realWalkWeight W x post u) +
              realWalkWeight W x mid x := by
          simpa using add_le_add hshort hmid
        have hcomm :
            (realWalkWeight W u pre' x + realWalkWeight W x post u) + realWalkWeight W x mid x =
              realWalkWeight W u pre' x +
                (realWalkWeight W x mid x + realWalkWeight W x post u) := by
          rw [add_assoc, add_comm (realWalkWeight W x post u)]
        rwa [← hcomm]

private theorem exists_short_realWalk [Fintype U] (W : U → U → WithTop ℝ)
    (hnonneg : ∀ u ms, (0 : WithTop ℝ) ≤ realWalkWeight W u ms u)
    (u v : U) (ms : List U) :
    ∃ ms' : List U, ms'.length < Fintype.card U ∧
      realWalkWeight W u ms' v ≤ realWalkWeight W u ms v := by
  induction hlen : ms.length using Nat.strong_induction_on generalizing ms with
  | ind n ih =>
    by_cases hlt : ms.length < Fintype.card U
    · exact ⟨ms, hlt, le_rfl⟩
    · have hnd : ¬ (u :: ms).Nodup := by
        intro hnodup
        have hle := hnodup.length_le_card
        simp only [List.length_cons] at hle
        omega
      rcases list_split_dup (u :: ms) hnd with ⟨pre, x, mid, post, hEq⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        have hmid := hnonneg u mid
        obtain ⟨ms', hms'len, hms'le⟩ := ih post.length (by simp [← hlen]; omega) post rfl
        refine ⟨ms', hms'len, le_trans hms'le ?_⟩
        rw [realWalkWeight_append]
        simpa using add_le_add hmid (le_refl (realWalkWeight W u post v))
      | cons a pre' =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        have hmid := hnonneg x mid
        obtain ⟨ms', hms'len, hms'le⟩ :=
          ih (pre' ++ x :: post).length (by simp [← hlen]; omega) (pre' ++ x :: post) rfl
        refine ⟨ms', hms'len, le_trans hms'le ?_⟩
        rw [realWalkWeight_append, realWalkWeight_append, realWalkWeight_append]
        have h1 : realWalkWeight W x post v ≤
            realWalkWeight W x mid x + realWalkWeight W x post v := by
          simpa using add_le_add hmid (le_refl (realWalkWeight W x post v))
        exact add_le_add le_rfl h1

/-- Minimum weight over walks of at most `k` edges (`0` edges allowed when `u = v`). -/
private noncomputable def realDistLE [Fintype U] [DecidableEq U]
    (W : U → U → WithTop ℝ) : ℕ → U → U → WithTop ℝ
  | 0, u, v => if u = v then 0 else ⊤
  | k + 1, u, v =>
    min (realDistLE W k u v) (Finset.univ.inf fun x ↦ realDistLE W k u x + W x v)

private theorem realDistLE_mono [Fintype U] [DecidableEq U] (W : U → U → WithTop ℝ)
    (k : ℕ) (u v : U) : realDistLE W (k + 1) u v ≤ realDistLE W k u v :=
  min_le_left _ _

private theorem realDistLE_step [Fintype U] [DecidableEq U] (W : U → U → WithTop ℝ)
    (k : ℕ) (u x v : U) :
    realDistLE W (k + 1) u v ≤ realDistLE W k u x + W x v :=
  le_trans (min_le_right _ _) (Finset.inf_le (Finset.mem_univ x))

private theorem realDistLE_self_le_zero [Fintype U] [DecidableEq U] (W : U → U → WithTop ℝ)
    (k : ℕ) (u : U) : realDistLE W k u u ≤ 0 := by
  induction k with
  | zero => simp [realDistLE]
  | succ k' ih => exact le_trans (realDistLE_mono W k' u u) ih

private theorem realDistLE_le_walkWeight [Fintype U] [DecidableEq U] (W : U → U → WithTop ℝ) :
    ∀ (k : ℕ) (u v : U) (ms : List U),
      ms.length < k → realDistLE W k u v ≤ realWalkWeight W u ms v
  | 0, _, _, _, h => by omega
  | k + 1, u, v, ms, h => by
    cases hrev : ms.reverse with
    | nil =>
      have hms : ms = [] := List.reverse_eq_nil_iff.1 hrev
      subst hms
      have h0 : realDistLE W k u u ≤ 0 := realDistLE_self_le_zero W k u
      calc realDistLE W (k + 1) u v
          ≤ realDistLE W k u u + W u v := realDistLE_step W k u u v
        _ ≤ 0 + W u v := add_le_add h0 le_rfl
        _ = W u v := zero_add _
    | cons x xsRev =>
      have hms : ms = xsRev.reverse ++ [x] := by
        have := congrArg List.reverse hrev
        simpa using this
      subst hms
      have hlen : xsRev.reverse.length < k := by
        simp only [List.length_append, List.length_singleton] at h
        omega
      have hwalk : realWalkWeight W u (xsRev.reverse ++ [x]) v =
          realWalkWeight W u xsRev.reverse x + W x v := by
        simpa using realWalkWeight_append W u x v xsRev.reverse []
      rw [hwalk]
      exact le_trans (realDistLE_step W k u x v)
        (add_le_add (realDistLE_le_walkWeight W k u x xsRev.reverse hlen) le_rfl)

private theorem realDistLE_cases [Fintype U] [DecidableEq U] (W : U → U → WithTop ℝ) :
    ∀ (k : ℕ) (u v : U),
      (u = v ∧ realDistLE W k u v = 0) ∨
      realDistLE W k u v = ⊤ ∨
      ∃ ms : List U, ms.length < k ∧ realWalkWeight W u ms v = realDistLE W k u v
  | 0, u, v => by
    by_cases h : u = v
    · exact Or.inl ⟨h, by simp [realDistLE, h]⟩
    · exact Or.inr (Or.inl (by simp [realDistLE, h]))
  | k + 1, u, v => by
    by_cases hle : realDistLE W k u v ≤ Finset.univ.inf fun x ↦ realDistLE W k u x + W x v
    · have hmin : realDistLE W (k + 1) u v = realDistLE W k u v := min_eq_left hle
      rw [hmin]
      rcases realDistLE_cases W k u v with h0 | htop | ⟨ms, hlen, hEq⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl htop)
      · exact Or.inr (Or.inr ⟨ms, Nat.lt_succ_of_lt hlen, hEq⟩)
    · have hmin : realDistLE W (k + 1) u v =
          Finset.univ.inf fun x ↦ realDistLE W k u x + W x v :=
        min_eq_right (le_of_not_ge hle)
      rw [hmin]
      by_cases hne : (Finset.univ : Finset U).Nonempty
      · obtain ⟨x, _, hxEq⟩ :=
          Finset.exists_mem_eq_inf (s := (Finset.univ : Finset U)) hne
            (fun x ↦ realDistLE W k u x + W x v)
        rw [hxEq]
        rcases realDistLE_cases W k u x with ⟨rfl, h0⟩ | htop | ⟨ms, hlen, hEq⟩
        · rw [h0, zero_add]
          exact Or.inr (Or.inr ⟨[], Nat.zero_lt_succ k, rfl⟩)
        · rw [htop, WithTop.top_add]
          exact Or.inr (Or.inl rfl)
        · refine Or.inr (Or.inr ⟨ms ++ [x], by simpa using Nat.succ_lt_succ hlen, ?_⟩)
          have hwalk : realWalkWeight W u (ms ++ [x]) v =
              realWalkWeight W u ms x + W x v := by
            simpa using realWalkWeight_append W u x v ms []
          rw [hwalk, hEq]
      · exact Or.inr (Or.inl (by simp [Finset.not_nonempty_iff_eq_empty.1 hne]))

/-- **General real-weighted potential theorem**: if a finite graph with weights in `WithTop ℝ` has
no negative-weight simple cycle, then there exists a potential `φ : U → ℝ` such that
`φ v - φ u ≤ r` for every finite edge `W u v = r`. -/
theorem exists_potential_of_no_neg_real_cycle [Finite U]
    (W : U → U → WithTop ℝ)
    (hsimple : ∀ u ms, (u :: ms).Nodup → (0 : WithTop ℝ) ≤ realWalkWeight W u ms u) :
    ∃ φ : U → ℝ, ∀ u v (r : ℝ), W u v = (r : WithTop ℝ) → φ v - φ u ≤ r := by
  classical
  have : Fintype U := Fintype.ofFinite U
  have hnonneg := realWalkWeight_nonneg_of_simple W hsimple
  let n := Fintype.card U
  have hstab : ∀ u v : U, realDistLE W (n + 1) u v = realDistLE W n u v := by
    intro u v
    apply le_antisymm (realDistLE_mono W n u v)
    rcases realDistLE_cases W (n + 1) u v with ⟨rfl, h0⟩ | htop | ⟨ms, _, hEq⟩
    · rw [h0]
      exact realDistLE_self_le_zero W n u
    · rw [htop]; exact le_top
    · rw [← hEq]
      obtain ⟨ms', hms'len, hms'le⟩ := exists_short_realWalk W hnonneg u v ms
      exact le_trans (realDistLE_le_walkWeight W n u v ms' hms'len) hms'le
  let d : U → WithTop ℝ := fun v ↦ Finset.univ.inf fun s ↦ realDistLE W n s v
  have hd_ne_top : ∀ v : U, d v ≠ ⊤ := by
    intro v
    have hle0 : d v ≤ 0 :=
      le_trans (Finset.inf_le (Finset.mem_univ v)) (realDistLE_self_le_zero W n v)
    intro htop
    rw [htop] at hle0
    exact WithTop.not_top_le_coe 0 hle0
  let φ : U → ℝ := fun v ↦ (d v).untop (hd_ne_top v)
  refine ⟨φ, fun u v r huv ↦ ?_⟩
  have hne : (Finset.univ : Finset U).Nonempty := ⟨u, Finset.mem_univ u⟩
  obtain ⟨s, _, hsEq⟩ := Finset.exists_mem_eq_inf (s := (Finset.univ : Finset U)) hne
    (fun s ↦ realDistLE W n s u)
  have htri : d v ≤ d u + W u v := by
    calc d v ≤ realDistLE W n s v := Finset.inf_le (Finset.mem_univ s)
      _ = realDistLE W (n + 1) s v := (hstab s v).symm
      _ ≤ realDistLE W n s u + W u v := realDistLE_step W n s u v
      _ = d u + W u v := by rw [← hsEq]
  have hcoe_u : (φ u : WithTop ℝ) = d u := WithTop.coe_untop (d u) (hd_ne_top u)
  have hcoe_v : (φ v : WithTop ℝ) = d v := WithTop.coe_untop (d v) (hd_ne_top v)
  rw [← hcoe_u, ← hcoe_v, huv, ← WithTop.coe_add, WithTop.coe_le_coe] at htri
  linarith

/-- Potential theorem normalized to `φ u₀ = 0` at a chosen reference vertex `u₀`. -/
theorem exists_potential_zero_at [Finite U] (u₀ : U)
    (W : U → U → WithTop ℝ)
    (hsimple : ∀ u ms, (u :: ms).Nodup → (0 : WithTop ℝ) ≤ realWalkWeight W u ms u) :
    ∃ φ : U → ℝ, φ u₀ = 0 ∧ ∀ u v (r : ℝ), W u v = (r : WithTop ℝ) → φ v - φ u ≤ r := by
  obtain ⟨φ, hφ⟩ := exists_potential_of_no_neg_real_cycle W hsimple
  refine ⟨fun u ↦ φ u - φ u₀, sub_self _, fun u v r huv ↦ ?_⟩
  have h := hφ u v r huv
  linarith

end RealPotential

/-! ### Distance Graphs (`DistGraph`) and Lemma C.5 (`lem:nvecycle`) -/

/-- A distance graph over variable set `V`, with vertex set `Option V` where `none` represents the
zero clock `0` and `some x` represents variable `x`. An edge `x → y` with weight `b` represents
the constraint `v(y) - v(x) ⋖ b`. -/
@[ext]
structure DistGraph (V : Type*) : Type _ where
  /-- Edge weight function `Option V → Option V → Bound`. -/
  weight : Option V → Option V → Bound

namespace DistGraph

variable {V : Type*}

/-- Extend a real valuation `v : V → ℝ` to `Option V` by setting `none ↦ 0`. -/
def evalVal (v : V → ℝ) : Option V → ℝ
  | none => 0
  | some x => v x

@[simp]
theorem evalVal_none (v : V → ℝ) : evalVal v none = 0 := by rfl

@[simp]
theorem evalVal_some (v : V → ℝ) (x : V) : evalVal v (some x) = v x := by rfl

/-- Valuation `v : V → ℝ` satisfies distance graph `G`. -/
def Sat (G : DistGraph V) (v : V → ℝ) : Prop :=
  ∀ x y : Option V, (G.weight x y).Sat (evalVal v y - evalVal v x)

theorem sat_iff (G : DistGraph V) (v : V → ℝ) :
    G.Sat v ↔ ∀ x y : Option V, (G.weight x y).Sat (evalVal v y - evalVal v x) := by rfl

/-- Semantics `⟦G⟧` of a distance graph `G`: the set of valuations satisfying all edge
constraints. -/
def semantics (G : DistGraph V) : Set (V → ℝ) :=
  {v | G.Sat v}

@[simp]
theorem mem_semantics_iff (G : DistGraph V) (v : V → ℝ) : v ∈ G.semantics ↔ G.Sat v := by rfl

/-- Total `Bound` weight of a nonempty walk `u → ms → v` in `G`. -/
def walkWeight (G : DistGraph V) : Option V → List (Option V) → Option V → Bound
  | u, [], v => G.weight u v
  | u, x :: xs, v => G.weight u x + G.walkWeight x xs v

@[simp]
theorem walkWeight_nil (G : DistGraph V) (u v : Option V) :
    G.walkWeight u [] v = G.weight u v := by rfl

@[simp]
theorem walkWeight_cons (G : DistGraph V) (u x : Option V) (xs : List (Option V)) (v : Option V) :
    G.walkWeight u (x :: xs) v = G.weight u x + G.walkWeight x xs v := by rfl

theorem walkWeight_append (G : DistGraph V) (u x v : Option V) (ms₁ ms₂ : List (Option V)) :
    G.walkWeight u (ms₁ ++ x :: ms₂) v = G.walkWeight u ms₁ x + G.walkWeight x ms₂ v := by
  induction ms₁ generalizing u with
  | nil => simp
  | cons y ys ih => simp [ih, add_assoc]

/-- Any valuation satisfying `G` satisfies every walk-weight bound `v(y) - v(x) ⋖ w(x ↝ y)`. -/
theorem sat_walkWeight {G : DistGraph V} {v : V → ℝ} (hv : G.Sat v) (x y : Option V)
    (ms : List (Option V)) :
    (G.walkWeight x ms y).Sat (evalVal v y - evalVal v x) := by
  induction ms generalizing x with
  | nil => exact hv x y
  | cons z zs ih =>
    have h1 := hv x z
    have h2 := ih z
    have hsum := Bound.sat_add h1 h2
    have heq : (evalVal v z - evalVal v x) + (evalVal v y - evalVal v z) =
        evalVal v y - evalVal v x := by ring
    rwa [heq] at hsum

/-- A distance graph `G` has a negative cycle if some nonempty closed walk has weight `< (≤, 0)`. -/
def HasNegCycle (G : DistGraph V) : Prop :=
  ∃ (u : Option V) (ms : List (Option V)), G.walkWeight u ms u < 0

theorem hasNegCycle_iff (G : DistGraph V) :
    G.HasNegCycle ↔ ∃ (u : Option V) (ms : List (Option V)), G.walkWeight u ms u < 0 := by rfl

/-- Intersection `G₁ ∩ G₂` of two distance graphs (pointwise minimum of edge weights). -/
def inter (G₁ G₂ : DistGraph V) : DistGraph V where
  weight x y := min (G₁.weight x y) (G₂.weight x y)

@[simp]
theorem inter_weight (G₁ G₂ : DistGraph V) (x y : Option V) :
    (G₁.inter G₂).weight x y = min (G₁.weight x y) (G₂.weight x y) := by rfl

theorem inter_sat_iff (G₁ G₂ : DistGraph V) (v : V → ℝ) :
    (G₁.inter G₂).Sat v ↔ G₁.Sat v ∧ G₂.Sat v := by
  constructor
  · intro h
    exact ⟨fun x y ↦ Bound.sat_mono (min_le_left _ _) (h x y),
      fun x y ↦ Bound.sat_mono (min_le_right _ _) (h x y)⟩
  · rintro ⟨h1, h2⟩ x y
    rw [inter_weight]
    rcases le_total (G₁.weight x y) (G₂.weight x y) with hle | hle
    · rw [min_eq_left hle]; exact h1 x y
    · rw [min_eq_right hle]; exact h2 x y

theorem inter_semantics (G₁ G₂ : DistGraph V) :
    (G₁.inter G₂).semantics = G₁.semantics ∩ G₂.semantics := by
  ext v
  exact inter_sat_iff G₁ G₂ v

/-- A distance graph `G` is canonical (all-pairs shortest-path closed) if diagonal entries are
`(≤, 0)` and the triangle inequality `w(x, z) ≤ w(x, y) + w(y, z)` holds everywhere. -/
def IsCanonical (G : DistGraph V) : Prop :=
  (∀ x : Option V, G.weight x x = 0) ∧
    ∀ x y z : Option V, G.weight x z ≤ G.weight x y + G.weight y z

theorem isCanonical_iff (G : DistGraph V) :
    G.IsCanonical ↔
      (∀ x : Option V, G.weight x x = 0) ∧
        ∀ x y z : Option V, G.weight x z ≤ G.weight x y + G.weight y z := by rfl

/-- Relating `realWalkWeight` of `ε`-perturbed DBM weights to `Bound.walkWeight`:
for any walk of length `ms.length + 1`, if the `Bound` weight is `(.finite s c)`, then the
perturbed real weight is at least `c - (ms.length + 1) * ε` (and equals `c` if `s = .le`). -/
theorem realWalkWeight_toRealWithEps_ge (G : DistGraph V) {ε : ℝ} (hε : 0 ≤ ε)
    (u v : Option V) (ms : List (Option V)) :
    match G.walkWeight u ms v with
    | .infty => realWalkWeight (fun x y ↦ (G.weight x y).toRealWithEps ε) u ms v = ⊤
    | .finite .le c =>
        realWalkWeight (fun x y ↦ (G.weight x y).toRealWithEps ε) u ms v = WithTop.some (c : ℝ)
    | .finite .lt c =>
        ∃ r : ℝ, realWalkWeight (fun x y ↦ (G.weight x y).toRealWithEps ε) u ms v = WithTop.some r ∧
          (c : ℝ) - ((ms.length + 1 : ℕ) : ℝ) * ε ≤ r := by
  induction ms generalizing u with
  | nil =>
    simp only [walkWeight_nil, realWalkWeight_nil, List.length_nil, zero_add, Nat.cast_one,
      one_mul]
    cases h : G.weight u v with
    | infty => rfl
    | finite s c =>
      cases s with
      | le => rfl
      | lt => exact ⟨(c : ℝ) - ε, rfl, le_rfl⟩
  | cons x xs ih =>
    simp only [walkWeight_cons, realWalkWeight_cons, List.length_cons]
    specialize ih x
    cases hw : G.weight u x with
    | infty =>
      simp only [Bound.infty_add, Bound.toRealWithEps_infty, WithTop.top_add]
    | finite s₁ c₁ =>
      cases hrest : G.walkWeight x xs v with
      | infty =>
        rw [hrest] at ih
        simp only [Bound.add_infty, ih, WithTop.add_top]
      | finite s₂ c₂ =>
        rw [hrest] at ih
        cases s₁ <;> cases s₂ <;>
          simp only [Bound.finite_add_finite, Strictness.lt_add, Strictness.add_lt,
            Strictness.le_add, Bound.toRealWithEps_finite_lt, Bound.toRealWithEps_finite_le] at ih ⊢
        · rcases ih with ⟨r, hr, hge⟩
          refine ⟨((c₁ : ℝ) - ε) + r, ?_, ?_⟩
          · rw [hr]; rfl
          · push_cast at hge ⊢; linarith
        · refine ⟨((c₁ : ℝ) - ε) + (c₂ : ℝ), ?_, ?_⟩
          · rw [ih]; rfl
          · push_cast
            have hnn : 0 ≤ ((xs.length : ℝ) + 1) * ε := by positivity
            linarith
        · rcases ih with ⟨r, hr, hge⟩
          refine ⟨(c₁ : ℝ) + r, ?_, ?_⟩
          · rw [hr]; rfl
          · push_cast at hge ⊢; linarith
        · rw [ih]
          change WithTop.some ((c₁ : ℝ) + (c₂ : ℝ)) = WithTop.some (((c₁ + c₂ : ℤ) : ℝ))
          push_cast; rfl

/-- **Lemma C.5 (`lem:nvecycle`, `main.tex:1619-1621`, citing Herbreteau et al. 2016)**:
A finite distance graph `G` has a negative cycle if and only if its semantics `⟦G⟧` is empty. -/
theorem hasNegCycle_iff_semantics_empty [Finite V] (G : DistGraph V) :
    G.HasNegCycle ↔ G.semantics = ∅ := by
  have : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨u, ms, hneg⟩
    ext v
    simp only [mem_semantics_iff, Set.mem_empty_iff_false, iff_false]
    intro hv
    have hsat := sat_walkWeight hv u u ms
    rw [sub_self] at hsat
    exact Bound.not_sat_zero_of_lt_zero hneg hsat
  · intro hempty
    by_contra hno
    let N : ℕ := Fintype.card (Option V)
    let ε : ℝ := 1 / ((N : ℝ) + 1)
    have hεpos : 0 < ε := by positivity
    have hsimple : ∀ (u : Option V) (ms : List (Option V)),
        (u :: ms).Nodup →
        (0 : WithTop ℝ) ≤ realWalkWeight (fun x y ↦ (G.weight x y).toRealWithEps ε) u ms u := by
      intro u ms hnd
      have hlen : ms.length + 1 ≤ N := by
        simpa [N] using hnd.length_le_card
      have hnotneg : ¬ G.walkWeight u ms u < 0 := fun hlt ↦ hno ⟨u, ms, hlt⟩
      have hge := realWalkWeight_toRealWithEps_ge G (le_of_lt hεpos) u u ms
      cases hw : G.walkWeight u ms u with
      | infty =>
        rw [hw] at hge
        rw [hge]
        exact le_top
      | finite s c =>
        rw [hw] at hge hnotneg
        cases s with
        | le =>
          rw [hge]
          have hc : 0 ≤ c := by
            by_contra hlt
            push Not at hlt
            exact hnotneg ((Bound.lt_zero_iff_finite _).2 (Or.inl ⟨c, hlt, rfl⟩))
          exact WithTop.coe_le_coe.2 (by exact_mod_cast hc)
        | lt =>
          rcases hge with ⟨r, hr, hbound⟩
          rw [hr]
          have hc : 1 ≤ c := by
            by_contra hlt
            push Not at hlt
            exact hnotneg ((Bound.lt_zero_iff_finite _).2 (Or.inr ⟨c, by omega, rfl⟩))
          have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
          have hlenR : ((ms.length + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlen
          have hmul : ((ms.length + 1 : ℕ) : ℝ) * ε ≤ (N : ℝ) * ε :=
            mul_le_mul_of_nonneg_right hlenR (le_of_lt hεpos)
          have hNε : (N : ℝ) * ε < 1 := by
            dsimp only [ε]
            rw [mul_one_div, div_lt_one (by positivity)]
            linarith
          exact WithTop.coe_le_coe.2 (by linarith)
    obtain ⟨φ, hφ0, hφ⟩ := exists_potential_zero_at (none : Option V)
      (fun x y ↦ (G.weight x y).toRealWithEps ε) hsimple
    have hsat : G.Sat (fun x ↦ φ (some x)) := by
      intro x y
      have heval : ∀ z : Option V, evalVal (fun a ↦ φ (some a)) z = φ z := by
        intro z; cases z <;> simp [hφ0]
      rw [heval x, heval y]
      cases hw : G.weight x y with
      | infty => trivial
      | finite s c =>
        cases s with
        | le => exact hφ x y (c : ℝ) (by simp [hw])
        | lt =>
          have hle := hφ x y ((c : ℝ) - ε) (by simp [hw])
          change φ y - φ x < (c : ℝ)
          linarith
    have hmem : (fun x ↦ φ (some x)) ∈ G.semantics := hsat
    rw [hempty] at hmem
    exact hmem

/-! ### Canonicalization -/

private theorem bound_walkWeight_nonneg_of_no_neg (G : DistGraph V) (hno : ¬ G.HasNegCycle)
    (u : Option V) (ms : List (Option V)) : (0 : Bound) ≤ G.walkWeight u ms u :=
  not_lt.1 fun hlt ↦ hno ⟨u, ms, hlt⟩

private theorem exists_short_boundWalk [Fintype V] (G : DistGraph V) (hno : ¬ G.HasNegCycle)
    (u v : Option V) (ms : List (Option V)) :
    ∃ ms' : List (Option V), ms'.length < Fintype.card (Option V) ∧
      G.walkWeight u ms' v ≤ G.walkWeight u ms v := by
  induction hlen : ms.length using Nat.strong_induction_on generalizing ms with
  | ind n ih =>
    by_cases hlt : ms.length < Fintype.card (Option V)
    · exact ⟨ms, hlt, le_rfl⟩
    · have hnd : ¬ (u :: ms).Nodup := by
        intro hnodup
        have hle := hnodup.length_le_card
        simp only [List.length_cons] at hle
        omega
      rcases list_split_dup (u :: ms) hnd with ⟨pre, x, mid, post, hEq⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        have hmid := bound_walkWeight_nonneg_of_no_neg G hno u mid
        obtain ⟨ms', hms'len, hms'le⟩ := ih post.length (by simp [← hlen]; omega) post rfl
        refine ⟨ms', hms'len, le_trans hms'le ?_⟩
        rw [walkWeight_append]
        calc G.walkWeight u post v = 0 + G.walkWeight u post v := (zero_add _).symm
          _ ≤ G.walkWeight u mid u + G.walkWeight u post v := Bound.add_le_add hmid le_rfl
      | cons a pre' =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        have hmid := bound_walkWeight_nonneg_of_no_neg G hno x mid
        obtain ⟨ms', hms'len, hms'le⟩ :=
          ih (pre' ++ x :: post).length (by simp [← hlen]; omega) (pre' ++ x :: post) rfl
        refine ⟨ms', hms'len, le_trans hms'le ?_⟩
        rw [walkWeight_append, walkWeight_append, walkWeight_append]
        have h1 : G.walkWeight x post v ≤ G.walkWeight x mid x + G.walkWeight x post v := by
          calc G.walkWeight x post v = 0 + G.walkWeight x post v := (zero_add _).symm
            _ ≤ G.walkWeight x mid x + G.walkWeight x post v := Bound.add_le_add hmid le_rfl
        exact Bound.add_le_add le_rfl h1

/-- Minimum `Bound` weight of a walk of length `≤ k` from `u` to `v` in `G`. -/
noncomputable def boundDistLE [Fintype V] [DecidableEq V] (G : DistGraph V) :
    ℕ → Option V → Option V → Bound
  | 0, u, v => if u = v then 0 else ⊤
  | k + 1, u, v =>
    min (G.boundDistLE k u v) (Finset.univ.inf fun x ↦ G.boundDistLE k u x + G.weight x v)

private theorem boundDistLE_mono [Fintype V] [DecidableEq V] (G : DistGraph V)
    (k : ℕ) (u v : Option V) : G.boundDistLE (k + 1) u v ≤ G.boundDistLE k u v :=
  min_le_left _ _

private theorem boundDistLE_step [Fintype V] [DecidableEq V] (G : DistGraph V)
    (k : ℕ) (u x v : Option V) :
    G.boundDistLE (k + 1) u v ≤ G.boundDistLE k u x + G.weight x v :=
  le_trans (min_le_right _ _) (Finset.inf_le (Finset.mem_univ x))

private theorem boundDistLE_self_le_zero [Fintype V] [DecidableEq V] (G : DistGraph V)
    (k : ℕ) (u : Option V) : G.boundDistLE k u u ≤ 0 := by
  induction k with
  | zero => simp [boundDistLE]
  | succ k' ih => exact le_trans (boundDistLE_mono G k' u u) ih

private theorem boundDistLE_le_walkWeight [Fintype V] [DecidableEq V] (G : DistGraph V) :
    ∀ (k : ℕ) (u v : Option V) (ms : List (Option V)),
      ms.length < k → G.boundDistLE k u v ≤ G.walkWeight u ms v
  | 0, _, _, _, h => by omega
  | k + 1, u, v, ms, h => by
    cases hrev : ms.reverse with
    | nil =>
      have hms : ms = [] := List.reverse_eq_nil_iff.1 hrev
      subst hms
      have h0 : G.boundDistLE k u u ≤ 0 := boundDistLE_self_le_zero G k u
      calc G.boundDistLE (k + 1) u v
          ≤ G.boundDistLE k u u + G.weight u v := boundDistLE_step G k u u v
        _ ≤ 0 + G.weight u v := Bound.add_le_add h0 le_rfl
        _ = G.weight u v := zero_add _
    | cons x xsRev =>
      have hms : ms = xsRev.reverse ++ [x] := by
        have := congrArg List.reverse hrev
        simpa using this
      subst hms
      have hlen : xsRev.reverse.length < k := by
        simp only [List.length_append, List.length_singleton] at h
        omega
      have hwalk : G.walkWeight u (xsRev.reverse ++ [x]) v =
          G.walkWeight u xsRev.reverse x + G.weight x v := by
        simpa using walkWeight_append G u x v xsRev.reverse []
      rw [hwalk]
      exact le_trans (boundDistLE_step G k u x v)
        (Bound.add_le_add (boundDistLE_le_walkWeight G k u x xsRev.reverse hlen) le_rfl)

private theorem boundDistLE_cases [Fintype V] [DecidableEq V] (G : DistGraph V) :
    ∀ (k : ℕ) (u v : Option V),
      (u = v ∧ G.boundDistLE k u v = 0) ∨
      G.boundDistLE k u v = ⊤ ∨
      ∃ ms : List (Option V), ms.length < k ∧ G.walkWeight u ms v = G.boundDistLE k u v
  | 0, u, v => by
    by_cases h : u = v
    · exact Or.inl ⟨h, by simp [boundDistLE, h]⟩
    · exact Or.inr (Or.inl (by simp [boundDistLE, h]))
  | k + 1, u, v => by
    by_cases hle : G.boundDistLE k u v ≤ Finset.univ.inf fun x ↦ G.boundDistLE k u x + G.weight x v
    · have hmin : G.boundDistLE (k + 1) u v = G.boundDistLE k u v := min_eq_left hle
      rw [hmin]
      rcases boundDistLE_cases G k u v with h0 | htop | ⟨ms, hlen, hEq⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl htop)
      · exact Or.inr (Or.inr ⟨ms, Nat.lt_succ_of_lt hlen, hEq⟩)
    · have hmin : G.boundDistLE (k + 1) u v =
          Finset.univ.inf fun x ↦ G.boundDistLE k u x + G.weight x v :=
        min_eq_right (le_of_not_ge hle)
      rw [hmin]
      have hne : (Finset.univ : Finset (Option V)).Nonempty := ⟨none, Finset.mem_univ none⟩
      obtain ⟨x, _, hxEq⟩ :=
        Finset.exists_mem_eq_inf (s := (Finset.univ : Finset (Option V))) hne
          (fun x ↦ G.boundDistLE k u x + G.weight x v)
      rw [hxEq]
      rcases boundDistLE_cases G k u x with ⟨rfl, h0⟩ | htop | ⟨ms, hlen, hEq⟩
      · rw [h0, zero_add]
        exact Or.inr (Or.inr ⟨[], Nat.zero_lt_succ k, rfl⟩)
      · rw [htop, Bound.top_eq, Bound.infty_add]
        exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨ms ++ [x], by simpa using Nat.succ_lt_succ hlen, ?_⟩)
        have hwalk : G.walkWeight u (ms ++ [x]) v = G.walkWeight u ms x + G.weight x v := by
          simpa using walkWeight_append G u x v ms []
        rw [hwalk, hEq]

/-- Canonical (all-pairs shortest-path) tightening of a finite distance graph `G`. -/
noncomputable def canonicalize [Fintype V] [DecidableEq V] (G : DistGraph V) : DistGraph V where
  weight x y := G.boundDistLE (Fintype.card (Option V)) x y

theorem canonicalize_weight_le [Fintype V] [DecidableEq V] (G : DistGraph V)
    (x y : Option V) : G.canonicalize.weight x y ≤ G.weight x y := by
  have hpos : 0 < Fintype.card (Option V) := Fintype.card_pos_iff.2 ⟨none⟩
  exact boundDistLE_le_walkWeight G (Fintype.card (Option V)) x y [] hpos

theorem canonicalize_le_walkWeight [Fintype V] [DecidableEq V] (G : DistGraph V)
    (hno : ¬ G.HasNegCycle) (x y : Option V) (ms : List (Option V)) :
    G.canonicalize.weight x y ≤ G.walkWeight x ms y := by
  obtain ⟨ms', hlen, hle⟩ := exists_short_boundWalk G hno x y ms
  exact le_trans (boundDistLE_le_walkWeight G _ x y ms' hlen) hle

/-- Canonicalization preserves the semantics `⟦G⟧`. -/
theorem canonicalize_semantics [Fintype V] [DecidableEq V] (G : DistGraph V) :
    G.canonicalize.semantics = G.semantics := by
  ext v
  simp only [mem_semantics_iff]
  constructor
  · intro hv x y
    exact Bound.sat_mono (canonicalize_weight_le G x y) (hv x y)
  · intro hv x y
    rcases boundDistLE_cases G (Fintype.card (Option V)) x y with ⟨rfl, h0⟩ | htop | ⟨ms, _, hEq⟩
    · change (G.boundDistLE (Fintype.card (Option V)) x x).Sat (evalVal v x - evalVal v x)
      rw [h0, sub_self, Bound.sat_zero_iff]
    · change (G.boundDistLE (Fintype.card (Option V)) x y).Sat _
      rw [htop]
      trivial
    · change (G.boundDistLE (Fintype.card (Option V)) x y).Sat _
      rw [← hEq]
      exact sat_walkWeight hv x y ms

theorem canonicalize_sat_iff [Fintype V] [DecidableEq V] (G : DistGraph V) (v : V → ℝ) :
    G.canonicalize.Sat v ↔ G.Sat v := by
  rw [← mem_semantics_iff, canonicalize_semantics, mem_semantics_iff]

/-- Canonicalization of a consistent distance graph is canonical (diagonal `0` and triangle
inequality). -/
theorem canonicalize_isCanonical [Fintype V] [DecidableEq V] (G : DistGraph V)
    (hno : ¬ G.HasNegCycle) : G.canonicalize.IsCanonical := by
  constructor
  · intro x
    apply le_antisymm
    · exact boundDistLE_self_le_zero G (Fintype.card (Option V)) x
    · rcases boundDistLE_cases G (Fintype.card (Option V)) x x with ⟨_, h0⟩ | htop | ⟨ms, _, hEq⟩
      · exact le_of_eq h0.symm
      · change 0 ≤ G.boundDistLE (Fintype.card (Option V)) x x
        rw [htop]; exact le_top
      · change 0 ≤ G.boundDistLE (Fintype.card (Option V)) x x
        rw [← hEq]
        exact bound_walkWeight_nonneg_of_no_neg G hno x ms
  · intro x y z
    change G.boundDistLE (Fintype.card (Option V)) x z ≤
      G.boundDistLE (Fintype.card (Option V)) x y + G.boundDistLE (Fintype.card (Option V)) y z
    rcases boundDistLE_cases G (Fintype.card (Option V)) x y with
        ⟨rfl, hxy⟩ | hxy | ⟨ms₁, _, hxy⟩
    · rw [hxy, zero_add]
    · rw [hxy, Bound.top_eq, Bound.infty_add]; exact le_top
    · rcases boundDistLE_cases G (Fintype.card (Option V)) y z with
          ⟨rfl, hyz⟩ | hyz | ⟨ms₂, _, hyz⟩
      · rw [hyz, add_zero]
      · rw [hyz, Bound.top_eq, Bound.add_infty]; exact le_top
      · rw [← hxy, ← hyz, ← walkWeight_append]
        exact canonicalize_le_walkWeight G hno x z (ms₁ ++ y :: ms₂)

end DistGraph

end Papers.arxiv_2501_17576
