module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Hou, Shadaj Laddad, Joseph M.
   Hellerstein, "Towards Relational Contextual Equality Saturation", arXiv:2507.11897,
   https://arxiv.org/abs/2507.11897. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Hom.Order
public import Mathlib.Order.Lattice
public import Mathlib.Order.Setoid.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.Order
public import Papers.arxiv_2507_11897.QuotientLattice

/-!
# Section 4 & Section 3: Context-Annotated Equivalence Relations and Case Studies

Formalizes Definition `def:labeled-lattice` (`main.tex`,
lines 436–443), its quotient-factorization and antitone-cardinality consequences
(`main.tex:445-543`), the branch-intersection update `ψ(⊥) = φ(⊥) ⊔ (φ(t) ⊓ φ(f))`
(`main.tex:460-467`), and concrete mathematical instantiations of the relational query
optimization (Section 3.1, `main.tex:221-306`, `453-458`) and conditional simplification
(Section 3.2, `main.tex:308-344`, `460-467`) case studies of
*Towards Relational Contextual Equality Saturation* (`arXiv:2507.11897`).

## Main definitions

* `Papers.arxiv_2507_11897.ContextAnnotatedEquivRel`: order-preserving map `φ : L →o Setoid A`
  from a bottomed lattice `(L, ⊥)` to the lattice of equivalence relations on `A`
  (Definition `def:labeled-lattice`, `main.tex:436-443`).
* `Papers.arxiv_2507_11897.contextFactorMap`: quotient map `A / φ(l₁) → A / φ(l₂)` induced by
  `l₁ ≤ l₂`.
* `Papers.arxiv_2507_11897.branchMeetUpdate`: order-preserving update propagating equivalences
  common to two branch contexts `t` and `f` into the base context `⊥` (`main.tex:460-467`).
* `Papers.arxiv_2507_11897.QueryPlan` and `queryOptContextEquiv`: two-element context lattice
  instantiation for sort-enforcer query optimization (Section 3.1, `main.tex:453-458`).
* `Papers.arxiv_2507_11897.CondExpr` and `condContextEquiv`: four-element diamond context
  lattice instantiation for conditional simplification (Section 3.2, `main.tex:319-344`, `460-467`).

## Main results

* `Papers.arxiv_2507_11897.context_base_le`, `context_factors_of_le`, `context_coarser_of_le`,
  and `context_card_antitone`: structural properties of context-annotated equivalence relations.
* `Papers.arxiv_2507_11897.contextFactorMap_id`, `contextFactorMap_comp`, and
  `context_canonicalizeNode_factor`: functorial on-the-fly canonicalization from lower-bound
  contexts (`main.tex:512-534`).
* `Papers.arxiv_2507_11897.branchMeetUpdate_bot`, `branchMeetUpdate_rel_bot_iff`,
  `branchMeetUpdate_eq_of_le_left`, and `branchMeetUpdate_eq_of_le_right`: algebraic properties of
  the conditional branch-intersection update (`main.tex:460-467`).
* `Papers.arxiv_2507_11897.queryOptContextEquiv_strict` and
  `condContextEquiv_branchMeetUpdate_simplifies`: verified case-study instantiations and
  non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2507_11897

universe u v

section ContextAnnotatedEquivRel

/-- Definition `def:labeled-lattice` (`main.tex:436-443`):
given a type `A` and a lattice `L`, a *context-annotated equivalence relation* is an
order-preserving map `φ : L →o Setoid A` satisfying `l₁ ≤ l₂ → φ l₁ ≤ φ l₂`. When `L` also
carries a bottom element `[OrderBot L]`, `context_base_le` ensures `φ ⊥ ≤ φ l` for all `l`. -/
abbrev ContextAnnotatedEquivRel (L : Type u) (A : Type v) [Lattice L] :
    Type (max u v) :=
  L →o Setoid A

variable {L : Type u} {A : Type v} [Lattice L]

/-- The base context `⊥` carries the fewest equivalences: `φ ⊥ ≤ φ l` for every context `l : L`
(`main.tex:448-451`). -/
theorem context_base_le [OrderBot L] (φ : ContextAnnotatedEquivRel L A) (l : L) :
    φ ⊥ ≤ φ l :=
  φ.monotone bot_le

/-- Moving up the context lattice preserves all existing equivalences (`main.tex:441-442`). -/
theorem context_le_of_le (φ : ContextAnnotatedEquivRel L A) {l₁ l₂ : L} (h : l₁ ≤ l₂) :
    φ l₁ ≤ φ l₂ :=
  φ.monotone h

/-- The factoring map `q : A / φ(l₁) → A / φ(l₂)` induced whenever `l₁ ≤ l₂` in the context
lattice (`main.tex:512-529`). -/
@[expose]
def contextFactorMap (φ : ContextAnnotatedEquivRel L A) {l₁ l₂ : L} (h : l₁ ≤ l₂) :
    Quotient (φ l₁) → Quotient (φ l₂) :=
  quotientFactorMap (φ.monotone h)

/-- The quotient map for context `l₂` factors through context `l₁` whenever `l₁ ≤ l₂`. -/
theorem contextFactorMap_comp_mk (φ : ContextAnnotatedEquivRel L A) {l₁ l₂ : L} (h : l₁ ≤ l₂) :
    quotientMap (φ l₂) = contextFactorMap φ h ∘ quotientMap (φ l₁) :=
  quotientFactorMap_comp_mk (φ.monotone h)

/-- Factoring along a reflexive context step `l ≤ l` is the identity map. -/
@[simp]
theorem contextFactorMap_id (φ : ContextAnnotatedEquivRel L A) (l : L) :
    contextFactorMap φ (le_refl l) = id := by
  funext x
  induction x using Quotient.ind with
  | _ a => rfl

/-- Factoring maps compose functorially along ordered chains `l₁ ≤ l₂ ≤ l₃` in the context
lattice. -/
theorem contextFactorMap_comp (φ : ContextAnnotatedEquivRel L A) {l₁ l₂ l₃ : L}
    (h₁₂ : l₁ ≤ l₂) (h₂₃ : l₂ ≤ l₃) :
    contextFactorMap φ h₂₃ ∘ contextFactorMap φ h₁₂ = contextFactorMap φ (le_trans h₁₂ h₂₃) := by
  funext x
  induction x using Quotient.ind with
  | _ a => rfl

/-- For any `l₁ ≤ l₂`, the quotient at `l₂` factors through the quotient at `l₁`. -/
theorem context_factors_of_le (φ : ContextAnnotatedEquivRel L A) {l₁ l₂ : L} (h : l₁ ≤ l₂) :
    QuotientFactors (φ l₁) (φ l₂) :=
  (prop_coarser (φ l₁) (φ l₂) (φ.monotone h)).1

/-- For any `l₁ ≤ l₂`, the quotient at `l₂` is coarser than the quotient at `l₁`. -/
theorem context_coarser_of_le (φ : ContextAnnotatedEquivRel L A) {l₁ l₂ : L} (h : l₁ ≤ l₂) :
    QuotientCoarser (φ l₁) (φ l₂) :=
  (prop_coarser (φ l₁) (φ l₂) (φ.monotone h)).2.1

/-- Antitonicity of the number of equivalence classes along the context lattice
(`main.tex:536-542`): if `l₁ ≤ l₂`, then `|A / φ(l₂)| ≤ |A / φ(l₁)|`. -/
theorem context_card_antitone (φ : ContextAnnotatedEquivRel L A) {l₁ l₂ : L} (h : l₁ ≤ l₂) :
    Cardinal.mk (Quotient (φ l₂)) ≤ Cardinal.mk (Quotient (φ l₁)) :=
  (quotientCardLe_iff (φ l₁) (φ l₂)).mp (prop_coarser (φ l₁) (φ l₂) (φ.monotone h)).2.2

/-- Finite-type antitonicity of e-class count along the context lattice (`main.tex:536-542`). -/
theorem context_natCard_antitone [Finite A] (φ : ContextAnnotatedEquivRel L A)
    {l₁ l₂ : L} (h : l₁ ≤ l₂) :
    Nat.card (Quotient (φ l₂)) ≤ Nat.card (Quotient (φ l₁)) :=
  natCard_quotient_le_of_le (φ.monotone h)

/-- Lower-bound recovery for canonicalized term e-nodes (`main.tex:520-531`): given a
context-annotated equivalence relation `φ` on `Term Sym` and any lower bound `l₀ ≤ l`, mapping the
canonicalized e-node at `l₀` along `contextFactorMap φ h` recovers the canonicalized e-node at
`l`. -/
theorem context_canonicalizeNode_factor {Sym : Type v} (φ : ContextAnnotatedEquivRel L (Term Sym))
    {l₀ l : L} (h : l₀ ≤ l) (t : Term Sym) :
    (canonicalizeNode (φ l₀) t).map (contextFactorMap φ h) = canonicalizeNode (φ l) t :=
  canonicalizeNode_factor_of_le (φ.monotone h) t

end ContextAnnotatedEquivRel

section BranchMeetUpdate

variable {L : Type u} {A : Type v} [Lattice L]

/-- Because `⊥ ≤ t` and `⊥ ≤ f`, monotonicity implies `φ ⊥ ≤ φ t ⊓ φ f`, so the base-context
update `φ ⊥ ⊔ (φ t ⊓ φ f)` (`main.tex:466-467`) equals `φ t ⊓ φ f`. -/
theorem bot_sup_branch_inf_eq [OrderBot L] (φ : ContextAnnotatedEquivRel L A) (t f : L) :
    φ ⊥ ⊔ (φ t ⊓ φ f) = φ t ⊓ φ f :=
  sup_of_le_right (le_inf (context_base_le φ t) (context_base_le φ f))

/-- The order-preserving branch-intersection update (`main.tex:460-467`) sending each context `l`
to `φ l ⊔ (φ t ⊓ φ f)`. It upgrades `φ ⊥` to `φ ⊥ ⊔ (φ t ⊓ φ f)` while preserving monotonicity
across the entire context lattice `L`. -/
def branchMeetUpdate (φ : ContextAnnotatedEquivRel L A) (t f : L) :
    ContextAnnotatedEquivRel L A where
  toFun l := φ l ⊔ (φ t ⊓ φ f)
  monotone' _ _ h := sup_le_sup_right (φ.monotone h) (φ t ⊓ φ f)

/-- Value of `branchMeetUpdate φ t f` at any context `l`. -/
theorem branchMeetUpdate_apply (φ : ContextAnnotatedEquivRel L A) (t f l : L) :
    branchMeetUpdate φ t f l = φ l ⊔ (φ t ⊓ φ f) := by
  rfl

/-- At the base context `⊥`, `branchMeetUpdate φ t f` yields the paper's exact update formula
`ψ(⊥) = φ(⊥) ⊔ (φ(t) ⊓ φ(f))` (`main.tex:466-467`). -/
theorem branchMeetUpdate_bot [OrderBot L] (φ : ContextAnnotatedEquivRel L A) (t f : L) :
    branchMeetUpdate φ t f ⊥ = φ ⊥ ⊔ (φ t ⊓ φ f) := by
  rfl

/-- At the base context `⊥`, `branchMeetUpdate φ t f ⊥` simplifies to the meet `φ t ⊓ φ f`. -/
theorem branchMeetUpdate_bot_eq_inf [OrderBot L] (φ : ContextAnnotatedEquivRel L A) (t f : L) :
    branchMeetUpdate φ t f ⊥ = φ t ⊓ φ f := by
  rw [branchMeetUpdate_bot]
  exact bot_sup_branch_inf_eq φ t f

/-- Two elements become equivalent in the updated base context `branchMeetUpdate φ t f ⊥` if and
only if they are equivalent in both branch contexts `t` and `f` (`main.tex:331-344`, `460-467`).
-/
theorem branchMeetUpdate_rel_bot_iff [OrderBot L] (φ : ContextAnnotatedEquivRel L A)
    (t f : L) (a b : A) :
    branchMeetUpdate φ t f ⊥ a b ↔ φ t a b ∧ φ f a b := by
  rw [branchMeetUpdate_bot_eq_inf]
  exact Setoid.inf_iff_and

/-- Contexts at or above branch `t` are unchanged by `branchMeetUpdate φ t f`. -/
theorem branchMeetUpdate_eq_of_le_left (φ : ContextAnnotatedEquivRel L A) {t f l : L}
    (ht : t ≤ l) :
    branchMeetUpdate φ t f l = φ l := by
  rw [branchMeetUpdate_apply]
  exact sup_of_le_left (le_trans inf_le_left (φ.monotone ht))

/-- Contexts at or above branch `f` are unchanged by `branchMeetUpdate φ t f`. -/
theorem branchMeetUpdate_eq_of_le_right (φ : ContextAnnotatedEquivRel L A) {t f l : L}
    (hf : f ≤ l) :
    branchMeetUpdate φ t f l = φ l := by
  rw [branchMeetUpdate_apply]
  exact sup_of_le_left (le_trans inf_le_right (φ.monotone hf))

/-- `branchMeetUpdate` is inflationary: `φ ≤ branchMeetUpdate φ t f`. -/
theorem le_branchMeetUpdate (φ : ContextAnnotatedEquivRel L A) (t f : L) :
    φ ≤ branchMeetUpdate φ t f := by
  intro l
  rw [branchMeetUpdate_apply]
  exact le_sup_left

/-- Applying `branchMeetUpdate` twice with the same branch contexts `t, f` is idempotent. -/
theorem branchMeetUpdate_idem (φ : ContextAnnotatedEquivRel L A) (t f : L) :
    branchMeetUpdate (branchMeetUpdate φ t f) t f = branchMeetUpdate φ t f := by
  ext l
  have ht : branchMeetUpdate φ t f t = φ t := branchMeetUpdate_eq_of_le_left φ le_rfl
  have hf : branchMeetUpdate φ t f f = φ f := branchMeetUpdate_eq_of_le_right φ le_rfl
  rw [branchMeetUpdate_apply, branchMeetUpdate_apply, ht, hf, sup_right_idem]

end BranchMeetUpdate

section QueryOptCaseStudy

/-- Algebraic relational query-plan syntax modeling the plans in Section 3.1
(`main.tex:221-306`, Figures `fig:join-plans` and `fig:join-plans-opt`). -/
inductive QueryPlan : Type
  | edges : QueryPlan
  | selectSource100 (p : QueryPlan) : QueryPlan
  | mergeJoin (l r : QueryPlan) : QueryPlan
  | hashJoin (l r : QueryPlan) : QueryPlan
  | sortOnTarget (p : QueryPlan) : QueryPlan
  | projectTarget (p : QueryPlan) : QueryPlan
  deriving DecidableEq

/-- Logical normal form erasing the physical distinction between `mergeJoin` and `hashJoin`
(valid underneath a sort enforcer where sort order is re-established, `main.tex:291-297`). -/
def QueryPlan.eraseJoinImpl : QueryPlan → QueryPlan
  | .edges => .edges
  | .selectSource100 p => .selectSource100 p.eraseJoinImpl
  | .mergeJoin l r => .hashJoin l.eraseJoinImpl r.eraseJoinImpl
  | .hashJoin l r => .hashJoin l.eraseJoinImpl r.eraseJoinImpl
  | .sortOnTarget p => .sortOnTarget p.eraseJoinImpl
  | .projectTarget p => .projectTarget p.eraseJoinImpl

/-- Context-annotated equivalence relation for Section 3.1 (`main.tex:453-458`) on the two-element
context lattice `Bool` (`⊥ = false` requires sort-order preservation; `true` is underneath a sort
enforcer where merge joins and hash joins are contextually equivalent). -/
def queryOptContextEquiv : ContextAnnotatedEquivRel Bool QueryPlan where
  toFun b := if b then Setoid.ker QueryPlan.eraseJoinImpl else ⊥
  monotone' b₁ b₂ h := by
    cases b₁ <;> cases b₂
    · exact le_rfl
    · exact bot_le
    · exact absurd h (by decide)
    · exact le_rfl

/-- Verification of Section 3.1 and Section 4 (`main.tex:284-297`, `453-458`):
* `queryOptContextEquiv ⊥ < queryOptContextEquiv true` strictly;
* in the base context `⊥`, `mergeJoin p q` and `hashJoin p q` are not equivalent;
* under the sort-enforcer context `true`, `mergeJoin p q` and `hashJoin p q` are equivalent. -/
theorem queryOptContextEquiv_strict (p q : QueryPlan) :
    queryOptContextEquiv ⊥ < queryOptContextEquiv true ∧
    ¬ queryOptContextEquiv ⊥ (.mergeJoin p q) (.hashJoin p q) ∧
    queryOptContextEquiv true (.mergeJoin p q) (.hashJoin p q) := by
  have hnot_bot : ¬ queryOptContextEquiv ⊥ (.mergeJoin p q) (.hashJoin p q) := by
    change QueryPlan.mergeJoin p q ≠ QueryPlan.hashJoin p q
    intro h
    cases h
  have htrue : queryOptContextEquiv true (.mergeJoin p q) (.hashJoin p q) := by
    change QueryPlan.eraseJoinImpl (.mergeJoin p q) = QueryPlan.eraseJoinImpl (.hashJoin p q)
    rfl
  refine ⟨lt_of_le_of_ne (context_base_le queryOptContextEquiv true) ?_, hnot_bot, htrue⟩
  intro heq
  exact hnot_bot (heq ▸ htrue)

end QueryOptCaseStudy

section ConditionalCaseStudy

/-- Boolean conditional expression syntax modeling Section 3.2 (`main.tex:318-344`). -/
inductive CondExpr : Type
  | aGtB : CondExpr
  | aLeB : CondExpr
  | not (e : CondExpr) : CondExpr
  | const (b : Bool) : CondExpr
  | ite (c t e : CondExpr) : CondExpr
  deriving DecidableEq

/-- Standard denotational evaluation of a `CondExpr` at integer inputs `a, b : ℤ`. -/
def CondExpr.eval (a b : ℤ) : CondExpr → Bool
  | .aGtB => decide (a > b)
  | .aLeB => decide (a ≤ b)
  | .not e => !(e.eval a b)
  | .const v => v
  | .ite c t e => if c.eval a b then t.eval a b else e.eval a b

/-- General context-insensitive base equivalence encoding only the rewrite `¬(a > b) ≡ a ≤ b`
before applying the branch-intersection rule (`main.tex:327-328`). -/
def condBaseRel : Setoid CondExpr :=
  Setoid.ker fun e ↦ if e = .not .aGtB then CondExpr.aLeB else e

/-- Equivalence relation valid in the `then` branch where `a > b` holds (`main.tex:323-325`). -/
def condThenRel : Setoid CondExpr where
  r e₁ e₂ := ∀ a b : ℤ, a > b → e₁.eval a b = e₂.eval a b
  iseqv :=
    ⟨fun _ _ _ _ ↦ rfl,
      fun h a b hab ↦ (h a b hab).symm,
      fun h₁ h₂ a b hab ↦ (h₁ a b hab).trans (h₂ a b hab)⟩

/-- Equivalence relation valid in the `else` branch where `¬(a > b)` holds (`main.tex:326-330`).
-/
def condElseRel : Setoid CondExpr where
  r e₁ e₂ := ∀ a b : ℤ, ¬ a > b → e₁.eval a b = e₂.eval a b
  iseqv :=
    ⟨fun _ _ _ _ ↦ rfl,
      fun h a b hab ↦ (h a b hab).symm,
      fun h₁ h₂ a b hab ↦ (h₁ a b hab).trans (h₂ a b hab)⟩

private theorem decide_not_gt_eq_le (a b : ℤ) : (!decide (a > b)) = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · have hngt : ¬ a > b := not_lt.mpr h
    simp [h, hngt]
  · have hgt : a > b := not_le.mp h
    simp [h, hgt]

private theorem condBaseRel_eval_eq {e₁ e₂ : CondExpr} (h : condBaseRel e₁ e₂) (a b : ℤ) :
    e₁.eval a b = e₂.eval a b := by
  change (if e₁ = .not .aGtB then CondExpr.aLeB else e₁) =
    (if e₂ = .not .aGtB then CondExpr.aLeB else e₂) at h
  by_cases h₁ : e₁ = .not .aGtB <;> by_cases h₂ : e₂ = .not .aGtB
  · rw [h₁, h₂]
  · simp only [h₁, h₂, ↓reduceIte] at h
    rw [h₁, ← h]
    exact decide_not_gt_eq_le a b
  · simp only [h₁, h₂, ↓reduceIte] at h
    rw [h₂, h]
    exact (decide_not_gt_eq_le a b).symm
  · simp only [h₁, h₂, ↓reduceIte] at h
    rw [h]

private theorem condBaseRel_le_condThenRel : condBaseRel ≤ condThenRel :=
  fun _ _ h a b _ ↦ condBaseRel_eval_eq h a b

private theorem condBaseRel_le_condElseRel : condBaseRel ≤ condElseRel :=
  fun _ _ h a b _ ↦ condBaseRel_eval_eq h a b

/-- Context-annotated equivalence relation on the four-element diamond lattice `Bool × Bool`
modeling Section 3.2 and Section 4 (`main.tex:319-344`, `460-467`), with base context
`⊥ = (false, false)`, `then` branch `t = (true, false)`, `else` branch `f = (false, true)`,
and inconsistent top context `⊤ = (true, true)`. -/
def condContextEquiv : ContextAnnotatedEquivRel (Bool × Bool) CondExpr where
  toFun
    | (false, false) => condBaseRel
    | (true, false) => condThenRel
    | (false, true) => condElseRel
    | (true, true) => ⊤
  monotone' c₁ c₂ h := by
    rcases c₁ with ⟨b₁, b₂⟩
    rcases c₂ with ⟨c₁, c₂⟩
    cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂
    · exact le_rfl
    · exact condBaseRel_le_condElseRel
    · exact condBaseRel_le_condThenRel
    · exact le_top
    · exact absurd h.2 (by decide)
    · exact le_rfl
    · exact absurd h.2 (by decide)
    · exact le_top
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact le_rfl
    · exact le_top
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.2 (by decide)
    · exact le_rfl

/-- The conditional example `(a > b) ? (a > b) : (a ≤ b)` from Section 3.2 (`main.tex:319`). -/
@[expose]
def condExampleExpr : CondExpr :=
  .ite .aGtB .aGtB .aLeB

/-- Verification of Section 3.2 and Section 4 (`main.tex:319-344`, `460-467`) for the conditional
expression `condExampleExpr = (a > b) ? (a > b) : (a ≤ b)`:
1. In the `then` branch `(true, false)`, `a > b ∼ true` and `condExampleExpr ∼ true`.
2. In the `else` branch `(false, true)`, `¬(a > b) ∼ true`, `¬(a > b) ∼ a ≤ b`,
   `a ≤ b ∼ true`, and `condExampleExpr ∼ true`.
3. In the initial base context `⊥`, `condExampleExpr` is not yet equated to `true`.
4. After the branch-meet update `branchMeetUpdate condContextEquiv (true, false) (false, true)`,
   `condExampleExpr ∼ true` holds at `⊥`, and the updated base relation is sound with respect
   to integer evaluation `CondExpr.eval`. -/
theorem condContextEquiv_branchMeetUpdate_simplifies :
    condContextEquiv (true, false) .aGtB (.const true) ∧
    condContextEquiv (true, false) condExampleExpr (.const true) ∧
    condContextEquiv (false, true) (.not .aGtB) (.const true) ∧
    condContextEquiv (false, true) (.not .aGtB) .aLeB ∧
    condContextEquiv (false, true) .aLeB (.const true) ∧
    condContextEquiv (false, true) condExampleExpr (.const true) ∧
    ¬ condContextEquiv ⊥ condExampleExpr (.const true) ∧
    branchMeetUpdate condContextEquiv (true, false) (false, true) ⊥
      condExampleExpr (.const true) ∧
    (∀ e₁ e₂ : CondExpr,
      branchMeetUpdate condContextEquiv (true, false) (false, true) ⊥ e₁ e₂ →
        ∀ a b : ℤ, e₁.eval a b = e₂.eval a b) := by
  have ht_gt : condContextEquiv (true, false) .aGtB (.const true) := by
    intro a b hab
    simp [CondExpr.eval, hab]
  have ht_e : condContextEquiv (true, false) condExampleExpr (.const true) := by
    intro a b hab
    simp [condExampleExpr, CondExpr.eval, hab]
  have hf_not : condContextEquiv (false, true) (.not .aGtB) (.const true) := by
    intro a b hab
    simp [CondExpr.eval, hab]
  have hf_not_le : condContextEquiv (false, true) (.not .aGtB) .aLeB := by
    intro a b _
    exact decide_not_gt_eq_le a b
  have hf_le : condContextEquiv (false, true) .aLeB (.const true) := by
    intro a b hab
    have hle : a ≤ b := not_lt.mp hab
    simp [CondExpr.eval, hle]
  have hf_e : condContextEquiv (false, true) condExampleExpr (.const true) := by
    intro a b hab
    have hle : a ≤ b := not_lt.mp hab
    simp [condExampleExpr, CondExpr.eval, hab, hle]
  have hnot_bot : ¬ condContextEquiv ⊥ condExampleExpr (.const true) := by
    change CondExpr.ite .aGtB .aGtB .aLeB ≠ CondExpr.const true
    intro h
    cases h
  have hpsi_e :
      branchMeetUpdate condContextEquiv (true, false) (false, true) ⊥
        condExampleExpr (.const true) :=
    (branchMeetUpdate_rel_bot_iff condContextEquiv (true, false) (false, true) _ _).mpr
      ⟨ht_e, hf_e⟩
  have hsound : ∀ e₁ e₂ : CondExpr,
      branchMeetUpdate condContextEquiv (true, false) (false, true) ⊥ e₁ e₂ →
        ∀ a b : ℤ, e₁.eval a b = e₂.eval a b := by
    intro e₁ e₂ h a b
    have ⟨ht, hf⟩ :=
      (branchMeetUpdate_rel_bot_iff condContextEquiv (true, false) (false, true) e₁ e₂).mp h
    by_cases hab : a > b
    · exact ht a b hab
    · exact hf a b hab
  exact ⟨ht_gt, ht_e, hf_not, hf_not_le, hf_le, hf_e, hnot_bot, hpsi_e, hsound⟩

end ConditionalCaseStudy

end Papers.arxiv_2507_11897
