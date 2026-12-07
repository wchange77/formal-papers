module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Vin, Kyle A. Miller, Daniel J.
   Fremont, "LeanLTL: A unifying framework for linear temporal logics in Lean",
   arXiv:2507.01780, https://arxiv.org/abs/2507.01780. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Defs
public import Papers.arxiv_2507_01780.Trace

/-!
# LeanLTL Trace Sets and Temporal Operators

Formalizes `TraceSet`, propositional and linear temporal logic operators (including both strong
and weak next), semantic entailment, first-order `push_ltl` unfolding lemmas, operator
equivalences, and temporal induction (`TraceSet.globally_induction`) from Sections 2, 3.1, and 3.3
of Eric Vin, Kyle A. Miller, and Daniel J. Fremont, *LeanLTL: A unifying framework for linear
temporal logics in Lean* (`arXiv:2507.01780`).

## Main definitions

* `Papers.arxiv_2507_01780.TraceSet`: semantic LTL formulas represented by their satisfying
  trace predicates `sat : Trace σ → Prop`, equipped with scoped satisfaction notation `t ⊨ p`.
* `Papers.arxiv_2507_01780.TraceSet.equivSet`: equivalence `TraceSet σ ≃ Set (Trace σ)`.
* Propositional connectives: `const`, `of`, `ttrue`, `ffalse`, `not`, `and`, `or`, `imp`, `iff`.
* Temporal operators: `snext` ($\mathrm{X}^s$), `wnext` ($\mathrm{X}^w$), `sshift`, `wshift`,
  `untilOp` ($\mathcal{U}$), `release` ($\mathcal{R}$), `eventually` ($\mathrm{F}$), `globally`
  ($\mathrm{G}$).
* Semantic entailment: `entail`, `entailInf` ($\models^i$), `entailFin`.

## Main results

* `Papers.arxiv_2507_01780.TraceSet.eventually_eq_ttrue_untilOp`:
  $\mathrm{F} p = \top \mathcal{U} p$.
* `Papers.arxiv_2507_01780.TraceSet.globally_eq_not_eventually_not`:
  $\mathrm{G} p = \neg \mathrm{F} \neg p$.
* `Papers.arxiv_2507_01780.TraceSet.wnext_eq_snext_or_not_snext_ttrue`:
  $\mathrm{X}^w p = (\mathrm{X}^s p) \lor \neg \mathrm{X}^s \top$.
* `Papers.arxiv_2507_01780.TraceSet.release_eq_not_untilOp_not`: duality between `release` and
  `untilOp` under the Section 2 argument-order convention.
* `Papers.arxiv_2507_01780.TraceSet.globally_induction`: induction over discrete time for
  proving $\mathrm{G} p$ on arbitrary (finite or infinite) traces.
* `Papers.arxiv_2507_01780.TraceSet.globally_of_snext_step`: strong-next induction implies
  both infinitude of the trace and $\mathrm{G} p$.
-/

public section

namespace Papers.arxiv_2507_01780

/-- Semantic representation of a linear temporal logic formula as its set of satisfying traces.

Matches Section 3.1 of `arXiv:2507.01780`. -/
structure TraceSet (σ : Type*) where
  /-- Trace satisfaction predicate. -/
  sat : Trace σ → Prop

/-- Scoped satisfaction notation `t ⊨ p` from Section 3.1 of `arXiv:2507.01780`. -/
scoped notation:50 t:51 " ⊨ " p:51 => TraceSet.sat p t

namespace TraceSet

variable {σ : Type*}

/-- Two trace sets are equal iff they are satisfied by the same traces. -/
@[ext]
theorem ext {p q : TraceSet σ} (h : ∀ t : Trace σ, (t ⊨ p) ↔ (t ⊨ q)) : p = q := by
  cases p
  cases q
  congr
  funext t
  exact propext (h t)

/-- `TraceSet σ` is equivalent to `Set (Trace σ)` (Section 3.1 of `arXiv:2507.01780`). -/
def equivSet (σ : Type*) : TraceSet σ ≃ Set (Trace σ) where
  toFun p := { t | t ⊨ p }
  invFun s := ⟨fun t ↦ t ∈ s⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Constant trace set holding on every trace iff `P` holds. -/
def const (P : Prop) : TraceSet σ :=
  ⟨fun _ ↦ P⟩

/-- Lift a state predicate `p : σ → Prop` to the present state (timestep `0`) of a trace. -/
def of (p : σ → Prop) : TraceSet σ :=
  ⟨fun t ↦ p t.head⟩

/-- Constant true trace set `⊤`. -/
def ttrue : TraceSet σ :=
  const True

/-- Constant false trace set `⊥`. -/
def ffalse : TraceSet σ :=
  const False

/-- Logical negation `¬ p`. -/
def not (p : TraceSet σ) : TraceSet σ :=
  ⟨fun t ↦ ¬ (t ⊨ p)⟩

/-- Logical conjunction `p ∧ q`. -/
def and (p q : TraceSet σ) : TraceSet σ :=
  ⟨fun t ↦ (t ⊨ p) ∧ (t ⊨ q)⟩

/-- Logical disjunction `p ∨ q`. -/
def or (p q : TraceSet σ) : TraceSet σ :=
  ⟨fun t ↦ (t ⊨ p) ∨ (t ⊨ q)⟩

/-- Logical implication `p → q`. -/
def imp (p q : TraceSet σ) : TraceSet σ :=
  ⟨fun t ↦ (t ⊨ p) → (t ⊨ q)⟩

/-- Logical bi-implication `p ↔ q`. -/
def iff (p q : TraceSet σ) : TraceSet σ :=
  ⟨fun t ↦ (t ⊨ p) ↔ (t ⊨ q)⟩

/-- Strong `k`-step shift: the trace has length `> k` and the `k`-shifted trace satisfies `p`. -/
def sshift (k : ℕ) (p : TraceSet σ) : TraceSet σ :=
  ⟨fun t ↦ ∃ hk : (k : ℕ∞) < t.length, t.shift k hk ⊨ p⟩

/-- Weak `k`-step shift: if `k < t.length`, then the `k`-shifted trace satisfies `p`. -/
def wshift (k : ℕ) (p : TraceSet σ) : TraceSet σ :=
  ⟨fun t ↦ ∀ hk : (k : ℕ∞) < t.length, t.shift k hk ⊨ p⟩

/-- Strong next `Xˢ p`: a next timestep exists (`1 < t.length`) and satisfies `p`. -/
def snext (p : TraceSet σ) : TraceSet σ :=
  sshift 1 p

/-- Weak next `Xʷ p`: either at the end of a finite trace, or the next timestep satisfies `p`. -/
def wnext (p : TraceSet σ) : TraceSet σ :=
  wshift 1 p

/-- Until `p U q`: `q` holds at some valid timestep `k` and `p` holds at all `j < k`. -/
def untilOp (p q : TraceSet σ) : TraceSet σ :=
  ⟨fun t ↦ ∃ (k : ℕ) (hk : (k : ℕ∞) < t.length),
    (t.shift k hk ⊨ q) ∧
    ∀ (j : ℕ) (hj : j < k),
      t.shift j (lt_trans (ENat.natCast_lt_natCast.mpr hj) hk) ⊨ p⟩

/-- Release `p R q`: `p` holds up until and including the first timestep where `q` holds,
or at every timestep if `q` never holds (matching Section 2 of `arXiv:2507.01780`). -/
def release (p q : TraceSet σ) : TraceSet σ :=
  ⟨fun t ↦ ∀ (k : ℕ) (hk : (k : ℕ∞) < t.length),
    (∀ (j : ℕ) (hj : j < k),
      ¬ (t.shift j (lt_trans (ENat.natCast_lt_natCast.mpr hj) hk) ⊨ q)) →
    t.shift k hk ⊨ p⟩

/-- Finally / eventually `F p`: `p` holds at some valid timestep `k < t.length`. -/
def eventually (p : TraceSet σ) : TraceSet σ :=
  ⟨fun t ↦ ∃ (k : ℕ) (hk : (k : ℕ∞) < t.length), t.shift k hk ⊨ p⟩

/-- Globally / always `G p`: `p` holds at every valid timestep `k < t.length`. -/
def globally (p : TraceSet σ) : TraceSet σ :=
  ⟨fun t ↦ ∀ (k : ℕ) (hk : (k : ℕ∞) < t.length), t.shift k hk ⊨ p⟩

/-- Semantic entailment `⊨ p`: `p` holds on every (finite or infinite) trace. -/
def entail (p : TraceSet σ) : Prop :=
  ∀ t : Trace σ, t ⊨ p

/-- Infinite-trace semantic entailment `⊨ⁱ p`: `p` holds on every infinite trace. -/
def entailInf (p : TraceSet σ) : Prop :=
  ∀ t : Trace σ, t.Infinite → t ⊨ p

/-- Finite-trace semantic entailment: `p` holds on every finite trace. -/
def entailFin (p : TraceSet σ) : Prop :=
  ∀ t : Trace σ, t.Finite → t ⊨ p

/-- Unfolding semantic entailment over all traces. -/
theorem sem_entail_iff (p : TraceSet σ) : p.entail ↔ ∀ t : Trace σ, t ⊨ p := by
  rfl

/-- Unfolding semantic entailment over infinite traces (matches Figure 1 of `arXiv:2507.01780`). -/
theorem sem_entail_inf_iff (p : TraceSet σ) :
    p.entailInf ↔ ∀ t : Trace σ, t.Infinite → t ⊨ p := by
  rfl

/-- Unfolding semantic entailment over finite traces. -/
theorem sem_entail_fin_iff (p : TraceSet σ) :
    p.entailFin ↔ ∀ t : Trace σ, t.Finite → t ⊨ p := by
  rfl

/-! ### `push_ltl` First-Order Semantic Characterization Lemmas -/

/-- Satisfaction of a constant proposition `const P`. -/
theorem sat_const_iff (t : Trace σ) (P : Prop) : (t ⊨ const P) ↔ P := by
  rfl

/-- Satisfaction of a lifted state predicate `of p`. -/
theorem sat_of_iff (t : Trace σ) (p : σ → Prop) : (t ⊨ of p) ↔ p t.head := by
  rfl

/-- Satisfaction of `ttrue`. -/
theorem sat_ttrue_iff (t : Trace σ) : (t ⊨ ttrue) ↔ True := by
  rfl

/-- Satisfaction of `ffalse`. -/
theorem sat_ffalse_iff (t : Trace σ) : (t ⊨ ffalse) ↔ False := by
  rfl

/-- Satisfaction of `p.not`. -/
theorem sat_not_iff (t : Trace σ) (p : TraceSet σ) : (t ⊨ p.not) ↔ ¬ (t ⊨ p) := by
  rfl

/-- Satisfaction of `p.and q`. -/
theorem sat_and_iff (t : Trace σ) (p q : TraceSet σ) :
    (t ⊨ p.and q) ↔ (t ⊨ p) ∧ (t ⊨ q) := by
  rfl

/-- Satisfaction of `p.or q`. -/
theorem sat_or_iff (t : Trace σ) (p q : TraceSet σ) :
    (t ⊨ p.or q) ↔ (t ⊨ p) ∨ (t ⊨ q) := by
  rfl

/-- Satisfaction of `p.imp q`. -/
theorem sat_imp_iff (t : Trace σ) (p q : TraceSet σ) :
    (t ⊨ p.imp q) ↔ ((t ⊨ p) → (t ⊨ q)) := by
  rfl

/-- Satisfaction of `p.iff q`. -/
theorem sat_iff_iff (t : Trace σ) (p q : TraceSet σ) :
    (t ⊨ p.iff q) ↔ ((t ⊨ p) ↔ (t ⊨ q)) := by
  rfl

/-- Satisfaction of `sshift k p`. -/
theorem sat_sshift_iff (t : Trace σ) (k : ℕ) (p : TraceSet σ) :
    (t ⊨ sshift k p) ↔ ∃ hk : (k : ℕ∞) < t.length, t.shift k hk ⊨ p := by
  rfl

/-- Satisfaction of `wshift k p`. -/
theorem sat_wshift_iff (t : Trace σ) (k : ℕ) (p : TraceSet σ) :
    (t ⊨ wshift k p) ↔ ∀ hk : (k : ℕ∞) < t.length, t.shift k hk ⊨ p := by
  rfl

/-- Satisfaction of strong next `p.snext`. -/
theorem sat_snext_iff (t : Trace σ) (p : TraceSet σ) :
    (t ⊨ p.snext) ↔ ∃ h : ((1 : ℕ) : ℕ∞) < t.length, t.shift 1 h ⊨ p := by
  rfl

/-- Satisfaction of weak next `p.wnext`. -/
theorem sat_wnext_iff (t : Trace σ) (p : TraceSet σ) :
    (t ⊨ p.wnext) ↔ ∀ h : ((1 : ℕ) : ℕ∞) < t.length, t.shift 1 h ⊨ p := by
  rfl

/-- Satisfaction of `p.untilOp q`. -/
theorem sat_untilOp_iff (t : Trace σ) (p q : TraceSet σ) :
    (t ⊨ p.untilOp q) ↔
      ∃ (k : ℕ) (hk : (k : ℕ∞) < t.length),
        (t.shift k hk ⊨ q) ∧
        ∀ (j : ℕ) (hj : j < k),
          t.shift j (lt_trans (ENat.natCast_lt_natCast.mpr hj) hk) ⊨ p := by
  rfl

/-- Satisfaction of `p.release q`. -/
theorem sat_release_iff (t : Trace σ) (p q : TraceSet σ) :
    (t ⊨ p.release q) ↔
      ∀ (k : ℕ) (hk : (k : ℕ∞) < t.length),
        (∀ (j : ℕ) (hj : j < k),
          ¬ (t.shift j (lt_trans (ENat.natCast_lt_natCast.mpr hj) hk) ⊨ q)) →
        t.shift k hk ⊨ p := by
  rfl

/-- Satisfaction of `p.eventually`. -/
theorem sat_eventually_iff (t : Trace σ) (p : TraceSet σ) :
    (t ⊨ p.eventually) ↔ ∃ (k : ℕ) (hk : (k : ℕ∞) < t.length), t.shift k hk ⊨ p := by
  rfl

/-- Satisfaction of `p.globally`. -/
theorem sat_globally_iff (t : Trace σ) (p : TraceSet σ) :
    (t ⊨ p.globally) ↔ ∀ (k : ℕ) (hk : (k : ℕ∞) < t.length), t.shift k hk ⊨ p := by
  rfl

/-- On an infinite trace, strong next holds iff the 1-shifted trace satisfies `p`. -/
theorem sat_snext_of_infinite_iff {t : Trace σ} (ht : t.Infinite) (p : TraceSet σ) :
    (t ⊨ p.snext) ↔ t.shift 1 (t.lt_length_of_infinite ht 1) ⊨ p := by
  rw [sat_snext_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨t.lt_length_of_infinite ht 1, h⟩⟩

/-- On an infinite trace, weak next holds iff the 1-shifted trace satisfies `p`. -/
theorem sat_wnext_of_infinite_iff {t : Trace σ} (ht : t.Infinite) (p : TraceSet σ) :
    (t ⊨ p.wnext) ↔ t.shift 1 (t.lt_length_of_infinite ht 1) ⊨ p := by
  rw [sat_wnext_iff]
  exact ⟨fun h ↦ h (t.lt_length_of_infinite ht 1), fun h _ ↦ h⟩

/-- On an infinite trace, strong next and weak next coincide. -/
theorem sat_snext_iff_wnext_of_infinite {t : Trace σ} (ht : t.Infinite) (p : TraceSet σ) :
    (t ⊨ p.snext) ↔ (t ⊨ p.wnext) := by
  rw [sat_snext_of_infinite_iff ht, sat_wnext_of_infinite_iff ht]

/-- On an infinite trace, `F p` holds iff `t.shift k _ ⊨ p` for some `k : ℕ`. -/
theorem sat_eventually_of_infinite_iff {t : Trace σ} (ht : t.Infinite) (p : TraceSet σ) :
    (t ⊨ p.eventually) ↔ ∃ k : ℕ, t.shift k (t.lt_length_of_infinite ht k) ⊨ p := by
  rw [sat_eventually_iff]
  exact ⟨fun ⟨k, _, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨k, t.lt_length_of_infinite ht k, h⟩⟩

/-- On an infinite trace, `G p` holds iff `t.shift k _ ⊨ p` for all `k : ℕ`. -/
theorem sat_globally_of_infinite_iff {t : Trace σ} (ht : t.Infinite) (p : TraceSet σ) :
    (t ⊨ p.globally) ↔ ∀ k : ℕ, t.shift k (t.lt_length_of_infinite ht k) ⊨ p := by
  rw [sat_globally_iff]
  exact ⟨fun h k ↦ h k (t.lt_length_of_infinite ht k), fun h k _ ↦ h k⟩

/-- On an infinite trace, `p U q` simplifies to unconditional natural-number quantification. -/
theorem sat_untilOp_of_infinite_iff {t : Trace σ} (ht : t.Infinite) (p q : TraceSet σ) :
    (t ⊨ p.untilOp q) ↔
      ∃ k : ℕ, (t.shift k (t.lt_length_of_infinite ht k) ⊨ q) ∧
        ∀ j < k, t.shift j (t.lt_length_of_infinite ht j) ⊨ p := by
  rw [sat_untilOp_iff]
  constructor
  · rintro ⟨k, _, hq, hp⟩
    exact ⟨k, hq, fun j hj ↦ hp j hj⟩
  · rintro ⟨k, hq, hp⟩
    exact ⟨k, t.lt_length_of_infinite ht k, hq, fun j hj ↦ hp j hj⟩

/-! ### Operator Identities and Fixed-Point Unfoldings (Section 2) -/

/-- `F p` is equivalent to `⊤ U p` (Section 2 of `arXiv:2507.01780`). -/
theorem eventually_eq_ttrue_untilOp (p : TraceSet σ) : p.eventually = ttrue.untilOp p := by
  apply TraceSet.ext
  intro t
  rw [sat_eventually_iff, sat_untilOp_iff]
  constructor
  · rintro ⟨k, hk, hp⟩
    exact ⟨k, hk, hp, fun _ _ ↦ trivial⟩
  · rintro ⟨k, hk, hp, _⟩
    exact ⟨k, hk, hp⟩

/-- `G p` is equivalent to `¬ F ¬ p` (Section 2 of `arXiv:2507.01780`). -/
theorem globally_eq_not_eventually_not (p : TraceSet σ) :
    p.globally = p.not.eventually.not := by
  apply TraceSet.ext
  intro t
  classical
  rw [sat_globally_iff, sat_not_iff, sat_eventually_iff]
  simp only [sat_not_iff, not_exists, not_not]

/-- `Xʷ p` is equivalent to `(Xˢ p) ∨ ¬ Xˢ ⊤` (Section 2 of `arXiv:2507.01780`). -/
theorem wnext_eq_snext_or_not_snext_ttrue (p : TraceSet σ) :
    p.wnext = p.snext.or ttrue.snext.not := by
  apply TraceSet.ext
  intro t
  classical
  rw [sat_wnext_iff, sat_or_iff, sat_snext_iff, sat_not_iff, sat_snext_iff]
  constructor
  · intro h
    by_cases h1 : ((1 : ℕ) : ℕ∞) < t.length
    · exact Or.inl ⟨h1, h h1⟩
    · exact Or.inr fun ⟨h1', _⟩ ↦ h1 h1'
  · rintro (⟨_, hp⟩ | hno) h1
    · exact hp
    · exact False.elim (hno ⟨h1, trivial⟩)

/-- Duality: `¬ Xˢ p = Xʷ ¬ p`. -/
theorem not_snext_eq_wnext_not (p : TraceSet σ) : p.snext.not = p.not.wnext := by
  apply TraceSet.ext
  intro t
  rw [sat_not_iff, sat_snext_iff, sat_wnext_iff]
  simp only [sat_not_iff, not_exists]

/-- Duality: `¬ Xʷ p = Xˢ ¬ p`. -/
theorem not_wnext_eq_snext_not (p : TraceSet σ) : p.wnext.not = p.not.snext := by
  apply TraceSet.ext
  intro t
  classical
  rw [sat_not_iff, sat_wnext_iff, sat_snext_iff]
  simp only [sat_not_iff, not_forall]

/-- Duality between `release` and `untilOp` under the Section 2 argument-order convention. -/
theorem release_eq_not_untilOp_not (p q : TraceSet σ) :
    p.release q = (q.not.untilOp p.not).not := by
  apply TraceSet.ext
  intro t
  classical
  rw [sat_release_iff, sat_not_iff, sat_untilOp_iff]
  simp only [sat_not_iff, not_exists, not_and]
  constructor
  · intro h k hk hp hq
    exact hp (h k hk hq)
  · intro h k hk hq
    by_contra hp
    exact h k hk hp hq

private lemma shift_one_shift_eq {t : Trace σ} {m : ℕ}
    (h1 : ((1 : ℕ) : ℕ∞) < t.length)
    (hm : (m : ℕ∞) < (t.shift 1 h1).length)
    (hsucc : ((m + 1 : ℕ) : ℕ∞) < t.length) :
    (t.shift 1 h1).shift m hm = t.shift (m + 1) hsucc := by
  rw [Trace.shift_shift]
  apply Trace.ext
  intro i
  rw [Trace.shift_toFun?, Trace.shift_toFun?, Nat.add_comm 1 m]

private lemma one_lt_of_succ_lt {L : ℕ∞} {m : ℕ} (hk : ((m + 1 : ℕ) : ℕ∞) < L) :
    ((1 : ℕ) : ℕ∞) < L := by
  cases L with
  | top => simp
  | coe n =>
    rw [ENat.natCast_lt_natCast] at hk ⊢
    omega

/-- Unfolding law for `globally`: `G p = p ∧ Xʷ (G p)`. -/
theorem globally_eq_and_wnext (p : TraceSet σ) : p.globally = p.and p.globally.wnext := by
  apply TraceSet.ext
  intro t
  rw [sat_globally_iff, sat_and_iff, sat_wnext_iff]
  constructor
  · intro h
    have h0 : ((0 : ℕ) : ℕ∞) < t.length := by rw [ENat.natCast_zero]; exact t.nempty
    refine ⟨?_, ?_⟩
    · simpa only [Trace.shift_zero] using h 0 h0
    · intro h1
      rw [sat_globally_iff]
      intro k hk
      rw [Trace.shift_shift]
      exact h (1 + k) ((Trace.lt_shift_length_iff h1).mp hk)
  · rintro ⟨h0, hnext⟩ k hk
    cases k with
    | zero =>
      simpa only [Trace.shift_zero] using h0
    | succ m =>
      have h1 : ((1 : ℕ) : ℕ∞) < t.length := one_lt_of_succ_lt hk
      have hgm : t.shift 1 h1 ⊨ p.globally := hnext h1
      rw [sat_globally_iff] at hgm
      have hm : (m : ℕ∞) < (t.shift 1 h1).length := by
        rw [Trace.lt_shift_length_iff h1, Nat.add_comm]
        exact hk
      rw [← shift_one_shift_eq h1 hm hk]
      exact hgm m hm

/-- Unfolding law for `eventually`: `F p = p ∨ Xˢ (F p)`. -/
theorem eventually_eq_or_snext (p : TraceSet σ) : p.eventually = p.or p.eventually.snext := by
  apply TraceSet.ext
  intro t
  rw [sat_eventually_iff, sat_or_iff, sat_snext_iff]
  constructor
  · rintro ⟨k, hk, hp⟩
    cases k with
    | zero =>
      left
      simpa only [Trace.shift_zero] using hp
    | succ m =>
      right
      have h1 : ((1 : ℕ) : ℕ∞) < t.length := one_lt_of_succ_lt hk
      refine ⟨h1, ?_⟩
      rw [sat_eventually_iff]
      have hm : (m : ℕ∞) < (t.shift 1 h1).length := by
        rw [Trace.lt_shift_length_iff h1, Nat.add_comm]
        exact hk
      refine ⟨m, hm, ?_⟩
      rwa [shift_one_shift_eq h1 hm hk]
  · rintro (h0 | ⟨h1, hfm⟩)
    · have h0' : ((0 : ℕ) : ℕ∞) < t.length := by rw [ENat.natCast_zero]; exact t.nempty
      exact ⟨0, h0', by simpa only [Trace.shift_zero] using h0⟩
    · rw [sat_eventually_iff] at hfm
      rcases hfm with ⟨m, hm, hp⟩
      refine ⟨1 + m, (Trace.lt_shift_length_iff h1).mp hm, ?_⟩
      rwa [← Trace.shift_shift]

/-- Unfolding law for `untilOp`: `p U q = q ∨ (p ∧ Xˢ (p U q))`. -/
theorem untilOp_eq_or_and_snext (p q : TraceSet σ) :
    p.untilOp q = q.or (p.and (p.untilOp q).snext) := by
  apply TraceSet.ext
  intro t
  rw [sat_untilOp_iff, sat_or_iff, sat_and_iff, sat_snext_iff]
  constructor
  · rintro ⟨k, hk, hq, hp⟩
    cases k with
    | zero =>
      left
      simpa only [Trace.shift_zero] using hq
    | succ m =>
      right
      have hp0 : t ⊨ p := by
        have h := hp 0 (Nat.zero_lt_succ m)
        simpa only [Trace.shift_zero] using h
      have h1 : ((1 : ℕ) : ℕ∞) < t.length := one_lt_of_succ_lt hk
      refine ⟨hp0, h1, ?_⟩
      rw [sat_untilOp_iff]
      have hm : (m : ℕ∞) < (t.shift 1 h1).length := by
        rw [Trace.lt_shift_length_iff h1, Nat.add_comm]
        exact hk
      refine ⟨m, hm, ?_, ?_⟩
      · rwa [shift_one_shift_eq h1 hm hk]
      · intro j hj
        rw [shift_one_shift_eq h1 (lt_trans (ENat.natCast_lt_natCast.mpr hj) hm)
          (lt_trans (ENat.natCast_lt_natCast.mpr (Nat.succ_lt_succ hj)) hk)]
        exact hp (j + 1) (Nat.succ_lt_succ hj)
  · rintro (hq0 | ⟨hp0, h1, hu⟩)
    · have h0 : ((0 : ℕ) : ℕ∞) < t.length := by rw [ENat.natCast_zero]; exact t.nempty
      exact ⟨0, h0, by simpa only [Trace.shift_zero] using hq0,
        fun j hj ↦ False.elim (Nat.not_lt_zero j hj)⟩
    · rw [sat_untilOp_iff] at hu
      rcases hu with ⟨m, hm, hqm, hpm⟩
      refine ⟨1 + m, (Trace.lt_shift_length_iff h1).mp hm, ?_, ?_⟩
      · rwa [← Trace.shift_shift]
      · intro j hj
        cases j with
        | zero =>
          simpa only [Trace.shift_zero] using hp0
        | succ r =>
          have hr : r < m := by omega
          rw [← shift_one_shift_eq h1 (lt_trans (ENat.natCast_lt_natCast.mpr hr) hm)
            (lt_trans (ENat.natCast_lt_natCast.mpr hj) ((Trace.lt_shift_length_iff h1).mp hm))]
          exact hpm r hr

/-- Idempotence of `globally`: `G (G p) = G p`. -/
theorem globally_globally (p : TraceSet σ) : p.globally.globally = p.globally := by
  apply TraceSet.ext
  intro t
  rw [sat_globally_iff]
  constructor
  · intro h
    have h0 : ((0 : ℕ) : ℕ∞) < t.length := by rw [ENat.natCast_zero]; exact t.nempty
    simpa only [Trace.shift_zero] using h 0 h0
  · intro h k hk
    rw [sat_globally_iff]
    intro m hm
    rw [Trace.shift_shift]
    rw [sat_globally_iff] at h
    exact h (k + m) ((Trace.lt_shift_length_iff hk).mp hm)

/-- Idempotence of `eventually`: `F (F p) = F p`. -/
theorem eventually_eventually (p : TraceSet σ) : p.eventually.eventually = p.eventually := by
  apply TraceSet.ext
  intro t
  rw [sat_eventually_iff]
  constructor
  · rintro ⟨k, hk, hf⟩
    rw [sat_eventually_iff] at hf
    rcases hf with ⟨m, hm, hp⟩
    rw [sat_eventually_iff]
    refine ⟨k + m, (Trace.lt_shift_length_iff hk).mp hm, ?_⟩
    rwa [← Trace.shift_shift]
  · intro h
    have h0 : ((0 : ℕ) : ℕ∞) < t.length := by rw [ENat.natCast_zero]; exact t.nempty
    exact ⟨0, h0, by simpa only [Trace.shift_zero] using h⟩

/-! ### Induction Principles (Section 3.3 & Figure 1) -/

/-- Time-induction principle for `G p` on arbitrary (finite or infinite) traces.

Matches `TraceSet.globally_induction` from Figure 1 and Section 3.3 of `arXiv:2507.01780`:
if `p` holds initially and `G (p → Xʷ p)` holds, then `G p` holds. -/
theorem globally_induction {t : Trace σ} {p : TraceSet σ}
    (h0 : t ⊨ p) (hstep : t ⊨ (p.imp p.wnext).globally) : t ⊨ p.globally := by
  rw [sat_globally_iff] at hstep ⊢
  intro k
  induction k with
  | zero =>
    intro h0'
    simpa only [Trace.shift_zero] using h0
  | succ m ih =>
    intro hsucc
    have hm : (m : ℕ∞) < t.length :=
      lt_trans (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self m)) hsucc
    have hpm : t.shift m hm ⊨ p := ih hm
    have hstepm := hstep m hm
    rw [sat_imp_iff, sat_wnext_iff] at hstepm
    have h1 : ((1 : ℕ) : ℕ∞) < (t.shift m hm).length := by
      rw [Trace.lt_shift_length_iff hm]
      exact hsucc
    have hnext := hstepm hpm h1
    rwa [Trace.shift_shift] at hnext

/-- Infinite-trace time-induction principle using strong next `Xˢ`. -/
theorem globally_induction_inf {t : Trace σ} (ht : t.Infinite) {p : TraceSet σ}
    (h0 : t ⊨ p) (hstep : t ⊨ (p.imp p.snext).globally) : t ⊨ p.globally := by
  apply globally_induction h0
  rw [sat_globally_iff] at hstep ⊢
  intro k hk
  have hsk := hstep k hk
  rw [sat_imp_iff] at hsk ⊢
  intro hp
  have hshiftInf : (t.shift k hk).Infinite := (Trace.shift_infinite_iff t k hk).mpr ht
  exact (sat_snext_iff_wnext_of_infinite hshiftInf p).mp (hsk hp)

/-- Strong-next induction automatically certifies both infinitude of the trace and `G p`. -/
theorem globally_of_snext_step {t : Trace σ} {p : TraceSet σ}
    (h0 : t ⊨ p) (hstep : t ⊨ (p.imp p.snext).globally) :
    t.Infinite ∧ (t ⊨ p.globally) := by
  rw [sat_globally_iff] at hstep
  have hmain : ∀ k : ℕ, ∃ hk : (k : ℕ∞) < t.length, t.shift k hk ⊨ p := by
    intro k
    induction k with
    | zero =>
      have h0' : ((0 : ℕ) : ℕ∞) < t.length := by rw [ENat.natCast_zero]; exact t.nempty
      exact ⟨h0', by simpa only [Trace.shift_zero] using h0⟩
    | succ m ih =>
      rcases ih with ⟨hm, hpm⟩
      have hsm := hstep m hm
      rw [sat_imp_iff, sat_snext_iff] at hsm
      rcases hsm hpm with ⟨h1, hnext⟩
      refine ⟨(Trace.lt_shift_length_iff hm).mp h1, ?_⟩
      rwa [Trace.shift_shift] at hnext
  have hinf : t.Infinite := by
    rw [Trace.infinite_iff_forall_lt]
    intro k
    exact (hmain k).1
  refine ⟨hinf, ?_⟩
  rw [sat_globally_iff]
  intro k _
  exact (hmain k).2

/-- On a finite trace of length `1` (a singleton), `Xˢ ⊤` is false while `Xʷ ⊥` is true. -/
theorem singleton_snext_wnext_separation (a : σ) :
    ¬ (Trace.singleton a ⊨ ttrue.snext) ∧ (Trace.singleton a ⊨ ffalse.wnext) := by
  constructor
  · rw [sat_snext_iff]
    rintro ⟨h1, _⟩
    rw [Trace.singleton_length] at h1
    exact lt_irrefl _ h1
  · rw [sat_wnext_iff]
    intro h1
    rw [Trace.singleton_length] at h1
    exact False.elim (lt_irrefl _ h1)

end TraceSet

end Papers.arxiv_2507_01780
