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

public import Papers.arxiv_2507_01780.TraceSet

/-!
# LeanLTL Trace Functions and Semantic Lifting Laws

Formalizes `TraceFun`, the `sget` / `wget` interface between trace functions and trace sets, and
the semantic expansion laws corresponding to Sections 3.1 and 3.2 of Eric Vin, Kyle A. Miller,
and Daniel J. Fremont, *LeanLTL: A unifying
framework for linear temporal logics in Lean* (`arXiv:2507.01780`).

## Main definitions

* `Papers.arxiv_2507_01780.TraceFun`: partial trace-valued functions `eval : Trace σ → Option α`.
* `Papers.arxiv_2507_01780.TraceFun.of`, `TraceFun.const`, `TraceFun.shift`, `TraceFun.next`,
  `TraceFun.ofTraceSet`, `TraceFun.none`: core trace-function combinators.
* `Papers.arxiv_2507_01780.TraceFun.sget`, `TraceFun.wget`: strong and weak binding of trace
  functions into `TraceSet`.
* `Papers.arxiv_2507_01780.TraceFun.toTraceSetStrong`, `TraceFun.toTraceSetWeak`: strong and
  weak interpretations of `TraceFun σ Prop` as `TraceSet σ`.

## Main results

* `Papers.arxiv_2507_01780.TraceFun.toTraceSetStrong_ofTraceSet`,
  `TraceFun.toTraceSetWeak_ofTraceSet`, `TraceFun.toTraceSetStrong_ne_weak`: round-trip and
  separation properties between `TraceSet σ` and `TraceFun σ Prop`.
* `Papers.arxiv_2507_01780.TraceFun.sget_wget_eq_false_of_none`,
  `TraceFun.sget_wget_ne_wget_sget`: strong-before-weak binding precedence (Section 3.2).
* `Papers.arxiv_2507_01780.TraceFun.snext_sget`, `TraceFun.wnext_wget`,
  `TraceFun.snext_sget_sget_const`, `TraceFun.wnext_wget_wget_const`: pushing next operators into
  arrow lifts (Section 3.2).
-/

public section

namespace Papers.arxiv_2507_01780

/-- Option-valued function on traces, used to embed arbitrary Lean expressions into temporal
formulas while tracking out-of-bounds accesses via `none`.

Matches Section 3.1 of `arXiv:2507.01780`. -/
structure TraceFun (σ α : Type*) where
  /-- Evaluate the trace function on a trace, returning `none` on exceptional/out-of-bounds
  access. -/
  eval : Trace σ → Option α

namespace TraceFun

variable {σ α β γ : Type*}

/-- Two trace functions are equal iff their evaluations agree on every trace. -/
@[ext]
theorem ext {f g : TraceFun σ α} (h : ∀ t : Trace σ, f.eval t = g.eval t) : f = g := by
  cases f
  cases g
  congr
  funext t
  exact h t

/-- Constant trace function always returning `some a`. -/
def const (a : α) : TraceFun σ α :=
  ⟨fun _ ↦ some a⟩

/-- Always-undefined trace function returning `none` on every trace. -/
def none : TraceFun σ α :=
  ⟨fun _ ↦ Option.none⟩

/-- Project a value from the current state (timestep `0`) of a trace. -/
def of (f : σ → α) : TraceFun σ α :=
  ⟨fun t ↦ some (f t.head)⟩

/-- Precompose a trace function with shifting the trace forward by `k` steps, returning `none`
past the end of a finite trace. -/
def shift (f : TraceFun σ α) (k : ℕ) : TraceFun σ α :=
  ⟨fun t ↦ (t.shift? k).bind f.eval⟩

/-- One-step forward shift of a trace function (`X f`). -/
def next (f : TraceFun σ α) : TraceFun σ α :=
  f.shift 1

/-- Cast a `TraceSet σ` into a `TraceFun σ Prop` (Section 3.1 of `arXiv:2507.01780`). -/
def ofTraceSet (p : TraceSet σ) : TraceFun σ Prop :=
  ⟨fun t ↦ some (t ⊨ p)⟩

/-- Apply a pure function `g : α → β` to the result of a trace function. -/
def map (g : α → β) (f : TraceFun σ α) : TraceFun σ β :=
  ⟨fun t ↦ (f.eval t).map g⟩

/-- Combine two trace functions via a binary function `g : α → β → γ`. -/
def map₂ (g : α → β → γ) (f₁ : TraceFun σ α) (f₂ : TraceFun σ β) : TraceFun σ γ :=
  ⟨fun t ↦ (f₁.eval t).bind fun a ↦ (f₂.eval t).map (g a)⟩

/-- Strong get `(←ˢ f)`: binds the value of `f` inside `p`, evaluating to `False` on `none`. -/
def sget (f : TraceFun σ α) (p : α → TraceSet σ) : TraceSet σ :=
  ⟨fun t ↦ ∃ a : α, f.eval t = some a ∧ (t ⊨ p a)⟩

/-- Weak get `(←ʷ f)`: binds the value of `f` inside `p`, evaluating to `True` on `none`. -/
def wget (f : TraceFun σ α) (p : α → TraceSet σ) : TraceSet σ :=
  ⟨fun t ↦ ∀ a : α, f.eval t = some a → (t ⊨ p a)⟩

/-- Convert a `TraceFun σ Prop` to `TraceSet σ` interpreting `none` as `False`. -/
def toTraceSetStrong (f : TraceFun σ Prop) : TraceSet σ :=
  f.sget TraceSet.const

/-- Convert a `TraceFun σ Prop` to `TraceSet σ` interpreting `none` as `True`. -/
def toTraceSetWeak (f : TraceFun σ Prop) : TraceSet σ :=
  f.wget TraceSet.const

/-! ### Evaluation and `push_ltl` Lemmas for `TraceFun` -/

/-- Evaluation of `const a`. -/
@[simp]
theorem eval_const (a : α) (t : Trace σ) : (const a).eval t = some a := by
  rfl

/-- Evaluation of `none`. -/
@[simp]
theorem eval_none (t : Trace σ) : (none (σ := σ) (α := α)).eval t = Option.none := by
  rfl

/-- Evaluation of `of f`. -/
@[simp]
theorem eval_of (f : σ → α) (t : Trace σ) : (of f).eval t = some (f t.head) := by
  rfl

/-- Evaluation of `ofTraceSet p`. -/
@[simp]
theorem eval_ofTraceSet (p : TraceSet σ) (t : Trace σ) :
    (ofTraceSet p).eval t = some (t ⊨ p) := by
  rfl

/-- Evaluation of `f.shift k` equals `some a` iff `k < t.length` and `f` evaluates to `some a`
on `t.shift k hk`. -/
theorem eval_shift_eq_some_iff (f : TraceFun σ α) (k : ℕ) (t : Trace σ) (a : α) :
    (f.shift k).eval t = some a ↔
      ∃ hk : (k : ℕ∞) < t.length, f.eval (t.shift k hk) = some a := by
  change (t.shift? k).bind f.eval = some a ↔ _
  constructor
  · intro h
    cases hsh : t.shift? k with
    | none =>
      rw [hsh] at h
      cases h
    | some t' =>
      rw [hsh] at h
      obtain ⟨hk, rfl⟩ := (t.shift?_eq_some_iff k t').mp hsh
      exact ⟨hk, h⟩
  · rintro ⟨hk, ha⟩
    rw [t.shift?_eq_some hk]
    exact ha

/-- Evaluation of `f.shift k` when `k < t.length`. -/
theorem eval_shift_of_lt (f : TraceFun σ α) {k : ℕ} {t : Trace σ} (hk : (k : ℕ∞) < t.length) :
    (f.shift k).eval t = f.eval (t.shift k hk) := by
  change (t.shift? k).bind f.eval = _
  rw [t.shift?_eq_some hk]
  rfl

/-- Evaluation of `f.shift k` when `t.length ≤ k` is `none`. -/
theorem eval_shift_of_le (f : TraceFun σ α) {k : ℕ} {t : Trace σ} (hk : t.length ≤ (k : ℕ∞)) :
    (f.shift k).eval t = Option.none := by
  change (t.shift? k).bind f.eval = _
  rw [t.shift?_eq_none hk]
  rfl

/-- Evaluation of `f.next` equals `some a` iff `1 < t.length` and `f` evaluates to `some a`
at the next step. -/
theorem eval_next_eq_some_iff (f : TraceFun σ α) (t : Trace σ) (a : α) :
    f.next.eval t = some a ↔
      ∃ h1 : ((1 : ℕ) : ℕ∞) < t.length, f.eval (t.shift 1 h1) = some a :=
  eval_shift_eq_some_iff f 1 t a

/-- Shifting a trace function by `0` leaves it unchanged. -/
@[simp]
theorem shift_zero (f : TraceFun σ α) : f.shift 0 = f := by
  apply TraceFun.ext
  intro t
  change (t.shift? 0).bind f.eval = f.eval t
  rw [Trace.shift?_zero]
  rfl

/-- Satisfaction of `f.sget p`. -/
theorem sat_sget_iff (t : Trace σ) (f : TraceFun σ α) (p : α → TraceSet σ) :
    (t ⊨ f.sget p) ↔ ∃ a : α, f.eval t = some a ∧ (t ⊨ p a) := by
  rfl

/-- Satisfaction of `f.wget p`. -/
theorem sat_wget_iff (t : Trace σ) (f : TraceFun σ α) (p : α → TraceSet σ) :
    (t ⊨ f.wget p) ↔ ∀ a : α, f.eval t = some a → (t ⊨ p a) := by
  rfl

/-- `sget` via `Option.elim`, returning `False` on `none` and `t ⊨ p a` on `some a`. -/
theorem sat_sget_iff_option_elim (t : Trace σ) (f : TraceFun σ α) (p : α → TraceSet σ) :
    (t ⊨ f.sget p) ↔ (f.eval t).elim False (fun a ↦ t ⊨ p a) := by
  rw [sat_sget_iff]
  cases h : f.eval t with
  | none => simp
  | some a => simp

/-- `wget` via `Option.elim`, returning `True` on `none` and `t ⊨ p a` on `some a`. -/
theorem sat_wget_iff_option_elim (t : Trace σ) (f : TraceFun σ α) (p : α → TraceSet σ) :
    (t ⊨ f.wget p) ↔ (f.eval t).elim True (fun a ↦ t ⊨ p a) := by
  rw [sat_wget_iff]
  cases h : f.eval t with
  | none => simp
  | some a => simp

/-- Strong get on a total state projection `of f` evaluates directly at `t.head`. -/
theorem sat_sget_of_iff (t : Trace σ) (f : σ → α) (p : α → TraceSet σ) :
    (t ⊨ (of f).sget p) ↔ (t ⊨ p (f t.head)) := by
  rw [sat_sget_iff]
  simp only [eval_of, Option.some.injEq, exists_eq_left']

/-- Weak get on a total state projection `of f` evaluates directly at `t.head`. -/
theorem sat_wget_of_iff (t : Trace σ) (f : σ → α) (p : α → TraceSet σ) :
    (t ⊨ (of f).wget p) ↔ (t ⊨ p (f t.head)) := by
  rw [sat_wget_iff]
  simp only [eval_of, Option.some.injEq, forall_eq']

/-- Strong get on `(of f).next` holds iff `1 < t.length` and `p (f (t.toFun 1 h1))` holds. -/
theorem sat_sget_next_of_iff (t : Trace σ) (f : σ → α) (p : α → TraceSet σ) :
    (t ⊨ (of f).next.sget p) ↔
      ∃ h1 : ((1 : ℕ) : ℕ∞) < t.length, t ⊨ p (f (t.toFun 1 h1)) := by
  rw [sat_sget_iff]
  constructor
  · rintro ⟨a, ha, hp⟩
    obtain ⟨h1, heval⟩ := (eval_next_eq_some_iff (of f) t a).mp ha
    rw [eval_of, Trace.shift_head] at heval
    cases heval
    exact ⟨h1, hp⟩
  · rintro ⟨h1, hp⟩
    refine ⟨f (t.toFun 1 h1), ?_, hp⟩
    rw [eval_next_eq_some_iff]
    exact ⟨h1, by rw [eval_of, Trace.shift_head]⟩

/-- Strong get on `(of f).next` over an infinite trace evaluates at timestep `1`. -/
theorem sat_sget_next_of_infinite_iff {t : Trace σ} (ht : t.Infinite)
    (f : σ → α) (p : α → TraceSet σ) :
    (t ⊨ (of f).next.sget p) ↔ (t ⊨ p (f (t.toFun 1 (t.lt_length_of_infinite ht 1)))) := by
  rw [sat_sget_next_of_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨t.lt_length_of_infinite ht 1, h⟩⟩

/-! ### Round-Trip, Duality, Binding Order, and `X`-Pushing Laws (Sections 3.1–3.2) -/

/-- Round-trip: `ofTraceSet` followed by `toTraceSetStrong` is the identity. -/
@[simp]
theorem toTraceSetStrong_ofTraceSet (p : TraceSet σ) :
    (ofTraceSet p).toTraceSetStrong = p := by
  apply TraceSet.ext
  intro t
  unfold toTraceSetStrong
  rw [sat_sget_iff]
  simp only [eval_ofTraceSet, Option.some.injEq, TraceSet.sat_const_iff, exists_eq_left']

/-- Round-trip: `ofTraceSet` followed by `toTraceSetWeak` is the identity. -/
@[simp]
theorem toTraceSetWeak_ofTraceSet (p : TraceSet σ) :
    (ofTraceSet p).toTraceSetWeak = p := by
  apply TraceSet.ext
  intro t
  unfold toTraceSetWeak
  rw [sat_wget_iff]
  simp only [eval_ofTraceSet, Option.some.injEq, TraceSet.sat_const_iff, forall_eq']

/-- On `TraceFun.none`, strong and weak interpretations into `TraceSet` strictly disagree
whenever the state type `σ` is nonempty (Section 3.1 of `arXiv:2507.01780`). -/
theorem toTraceSetStrong_ne_weak [Nonempty σ] :
    (none (σ := σ) (α := Prop)).toTraceSetStrong ≠ (none (σ := σ) (α := Prop)).toTraceSetWeak := by
  intro heq
  obtain ⟨s⟩ := ‹Nonempty σ›
  have hsat : (Trace.singleton s ⊨ (none (σ := σ) (α := Prop)).toTraceSetStrong) ↔
      (Trace.singleton s ⊨ (none (σ := σ) (α := Prop)).toTraceSetWeak) := by
    rw [heq]
  have hfalse : ¬ (Trace.singleton s ⊨ (none (σ := σ) (α := Prop)).toTraceSetStrong) := by
    unfold toTraceSetStrong
    rw [sat_sget_iff]
    rintro ⟨a, ha, _⟩
    cases ha
  have htrue : Trace.singleton s ⊨ (none (σ := σ) (α := Prop)).toTraceSetWeak := by
    unfold toTraceSetWeak
    rw [sat_wget_iff]
    intro a ha
    cases ha
  exact hfalse (hsat.mpr htrue)

/-- Duality: `¬ (f.sget p) = f.wget (fun a ↦ (p a).not)`. -/
theorem not_sget_eq_wget_not (f : TraceFun σ α) (p : α → TraceSet σ) :
    (f.sget p).not = f.wget (fun a ↦ (p a).not) := by
  apply TraceSet.ext
  intro t
  rw [TraceSet.sat_not_iff, sat_sget_iff, sat_wget_iff]
  simp only [TraceSet.sat_not_iff, not_exists, not_and]

/-- Duality: `¬ (f.wget p) = f.sget (fun a ↦ (p a).not)`. -/
theorem not_wget_eq_sget_not (f : TraceFun σ α) (p : α → TraceSet σ) :
    (f.wget p).not = f.sget (fun a ↦ (p a).not) := by
  apply TraceSet.ext
  intro t
  classical
  rw [TraceSet.sat_not_iff, sat_wget_iff, sat_sget_iff]
  simp only [TraceSet.sat_not_iff, not_forall]
  exact ⟨fun ⟨a, ha, hp⟩ ↦ ⟨a, ha, hp⟩, fun ⟨a, ha, hp⟩ ↦ ⟨a, ha, hp⟩⟩

/-- Two strong gets commute. -/
theorem sget_comm (f : TraceFun σ α) (g : TraceFun σ β) (p : α → β → TraceSet σ) :
    f.sget (fun a ↦ g.sget (p a)) = g.sget (fun b ↦ f.sget (fun a ↦ p a b)) := by
  apply TraceSet.ext
  intro t
  simp only [sat_sget_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hp⟩
    exact ⟨b, hb, a, ha, hp⟩
  · rintro ⟨b, hb, a, ha, hp⟩
    exact ⟨a, ha, b, hb, hp⟩

/-- Two weak gets commute. -/
theorem wget_comm (f : TraceFun σ α) (g : TraceFun σ β) (p : α → β → TraceSet σ) :
    f.wget (fun a ↦ g.wget (p a)) = g.wget (fun b ↦ f.wget (fun a ↦ p a b)) := by
  apply TraceSet.ext
  intro t
  simp only [sat_wget_iff]
  exact ⟨fun h b hb a ha ↦ h a ha b hb, fun h a ha b hb ↦ h b hb a ha⟩

/-- Strong-before-weak binding convention (Section 3.2 of `arXiv:2507.01780`): when a strong get
is bound outside a weak get and `f.eval t = none`, the formula evaluates to `False` regardless of
`g` (even if `g.eval t = none`). -/
theorem sget_wget_eq_false_of_none {t : Trace σ} {f : TraceFun σ α} (hf : f.eval t = Option.none)
    (g : TraceFun σ β) (p : α → β → TraceSet σ) :
    ¬ (t ⊨ f.sget (fun a ↦ g.wget (p a))) := by
  rw [sat_sget_iff]
  rintro ⟨a, ha, _⟩
  rw [hf] at ha
  cases ha

/-- Binding order between `sget` and `wget` genuinely differs when both trace functions return
`none`: `sget` outside `wget` evaluates to `False`, while `wget` outside `sget` evaluates to
`True`. -/
theorem sget_wget_ne_wget_sget [Nonempty σ] (p : α → β → TraceSet σ) :
    (none : TraceFun σ α).sget (fun a ↦ (none : TraceFun σ β).wget (p a)) ≠
      (none : TraceFun σ β).wget (fun b ↦ (none : TraceFun σ α).sget (fun a ↦ p a b)) := by
  intro heq
  obtain ⟨s⟩ := ‹Nonempty σ›
  have hsat :
      (Trace.singleton s ⊨ (none : TraceFun σ α).sget (fun a ↦ (none : TraceFun σ β).wget (p a))) ↔
      (Trace.singleton s ⊨
        (none : TraceFun σ β).wget (fun b ↦ (none : TraceFun σ α).sget (fun a ↦ p a b))) := by
    rw [heq]
  have hfalse :
      ¬ (Trace.singleton s ⊨
        (none : TraceFun σ α).sget (fun a ↦ (none : TraceFun σ β).wget (p a))) :=
    sget_wget_eq_false_of_none rfl none p
  have htrue :
      Trace.singleton s ⊨
        (none : TraceFun σ β).wget (fun b ↦ (none : TraceFun σ α).sget (fun a ↦ p a b)) := by
    rw [sat_wget_iff]
    intro b hb
    cases hb
  exact hfalse (hsat.mpr htrue)

/-- Pushing strong next into `sget`: `Xˢ (f.sget p) = f.next.sget (fun a ↦ (p a).snext)`. -/
theorem snext_sget (f : TraceFun σ α) (p : α → TraceSet σ) :
    (f.sget p).snext = f.next.sget (fun a ↦ (p a).snext) := by
  apply TraceSet.ext
  intro t
  rw [TraceSet.sat_snext_iff, sat_sget_iff]
  constructor
  · rintro ⟨h1, hsat⟩
    rw [sat_sget_iff] at hsat
    rcases hsat with ⟨a, ha, hp⟩
    refine ⟨a, (eval_next_eq_some_iff f t a).mpr ⟨h1, ha⟩, ?_⟩
    rw [TraceSet.sat_snext_iff]
    exact ⟨h1, hp⟩
  · rintro ⟨a, ha, hp⟩
    obtain ⟨h1, hfa⟩ := (eval_next_eq_some_iff f t a).mp ha
    rw [TraceSet.sat_snext_iff] at hp
    rcases hp with ⟨_, hpa⟩
    refine ⟨h1, ?_⟩
    rw [sat_sget_iff]
    exact ⟨a, hfa, hpa⟩

/-- Pushing weak next into `wget`: `Xʷ (f.wget p) = f.next.wget (fun a ↦ (p a).wnext)`. -/
theorem wnext_wget (f : TraceFun σ α) (p : α → TraceSet σ) :
    (f.wget p).wnext = f.next.wget (fun a ↦ (p a).wnext) := by
  apply TraceSet.ext
  intro t
  rw [TraceSet.sat_wnext_iff, sat_wget_iff]
  constructor
  · intro h a ha
    obtain ⟨h1, hfa⟩ := (eval_next_eq_some_iff f t a).mp ha
    rw [TraceSet.sat_wnext_iff]
    intro _
    have hs := h h1
    rw [sat_wget_iff] at hs
    exact hs a hfa
  · intro h h1
    rw [sat_wget_iff]
    intro a hfa
    have hp := h a ((eval_next_eq_some_iff f t a).mpr ⟨h1, hfa⟩)
    rw [TraceSet.sat_wnext_iff] at hp
    exact hp h1

/-- Pushing strong next into a unary predicate lifted via `sget` (Section 3.2 of
`arXiv:2507.01780`). -/
theorem snext_sget_const (f : TraceFun σ α) (P : α → Prop) :
    (f.sget (fun a ↦ TraceSet.const (P a))).snext =
      f.next.sget (fun a ↦ TraceSet.const (P a)) := by
  apply TraceSet.ext
  intro t
  rw [TraceSet.sat_snext_iff, sat_sget_iff]
  constructor
  · rintro ⟨h1, hsat⟩
    rw [sat_sget_iff] at hsat
    rcases hsat with ⟨a, ha, hPa⟩
    exact ⟨a, (eval_next_eq_some_iff f t a).mpr ⟨h1, ha⟩,
      (TraceSet.sat_const_iff t (P a)).mpr ((TraceSet.sat_const_iff _ (P a)).mp hPa)⟩
  · rintro ⟨a, ha, hPa⟩
    obtain ⟨h1, hfa⟩ := (eval_next_eq_some_iff f t a).mp ha
    refine ⟨h1, ?_⟩
    rw [sat_sget_iff]
    exact ⟨a, hfa, (TraceSet.sat_const_iff _ (P a)).mpr ((TraceSet.sat_const_iff t (P a)).mp hPa)⟩

/-- Pushing weak next into a unary predicate lifted via `wget`. -/
theorem wnext_wget_const (f : TraceFun σ α) (P : α → Prop) :
    (f.wget (fun a ↦ TraceSet.const (P a))).wnext =
      f.next.wget (fun a ↦ TraceSet.const (P a)) := by
  apply TraceSet.ext
  intro t
  rw [TraceSet.sat_wnext_iff, sat_wget_iff]
  constructor
  · intro h a ha
    obtain ⟨h1, hfa⟩ := (eval_next_eq_some_iff f t a).mp ha
    have hs := h h1
    rw [sat_wget_iff] at hs
    exact (TraceSet.sat_const_iff t (P a)).mpr ((TraceSet.sat_const_iff _ (P a)).mp (hs a hfa))
  · intro h h1
    rw [sat_wget_iff]
    intro a hfa
    exact (TraceSet.sat_const_iff _ (P a)).mpr
      ((TraceSet.sat_const_iff t (P a)).mp (h a ((eval_next_eq_some_iff f t a).mpr ⟨h1, hfa⟩)))

/-- Pushing strong next into a binary relation lifted via `sget`: corresponds directly to the
Section 3.2 rule `LLTL[X ((← a) < (← b))] = LLTL[(← X a) < (← X b)]`. -/
theorem snext_sget_sget_const (f : TraceFun σ α) (g : TraceFun σ β) (R : α → β → Prop) :
    (f.sget (fun a ↦ g.sget (fun b ↦ TraceSet.const (R a b)))).snext =
      f.next.sget (fun a ↦ g.next.sget (fun b ↦ TraceSet.const (R a b))) := by
  apply TraceSet.ext
  intro t
  rw [TraceSet.sat_snext_iff, sat_sget_iff]
  constructor
  · rintro ⟨h1, hsat⟩
    rw [sat_sget_iff] at hsat
    rcases hsat with ⟨a, ha, hsat2⟩
    rw [sat_sget_iff] at hsat2
    rcases hsat2 with ⟨b, hb, hR⟩
    refine ⟨a, (eval_next_eq_some_iff f t a).mpr ⟨h1, ha⟩, ?_⟩
    rw [sat_sget_iff]
    exact ⟨b, (eval_next_eq_some_iff g t b).mpr ⟨h1, hb⟩,
      (TraceSet.sat_const_iff t (R a b)).mpr ((TraceSet.sat_const_iff _ (R a b)).mp hR)⟩
  · rintro ⟨a, ha, hsat2⟩
    obtain ⟨h1, hfa⟩ := (eval_next_eq_some_iff f t a).mp ha
    rw [sat_sget_iff] at hsat2
    rcases hsat2 with ⟨b, hb, hR⟩
    obtain ⟨_, hgb⟩ := (eval_next_eq_some_iff g t b).mp hb
    refine ⟨h1, ?_⟩
    rw [sat_sget_iff]
    refine ⟨a, hfa, ?_⟩
    rw [sat_sget_iff]
    exact ⟨b, hgb, (TraceSet.sat_const_iff _ (R a b)).mpr
      ((TraceSet.sat_const_iff t (R a b)).mp hR)⟩

/-- Pushing weak next into a binary relation lifted via `wget`. -/
theorem wnext_wget_wget_const (f : TraceFun σ α) (g : TraceFun σ β) (R : α → β → Prop) :
    (f.wget (fun a ↦ g.wget (fun b ↦ TraceSet.const (R a b)))).wnext =
      f.next.wget (fun a ↦ g.next.wget (fun b ↦ TraceSet.const (R a b))) := by
  apply TraceSet.ext
  intro t
  rw [TraceSet.sat_wnext_iff, sat_wget_iff]
  constructor
  · intro h a ha
    obtain ⟨h1, hfa⟩ := (eval_next_eq_some_iff f t a).mp ha
    rw [sat_wget_iff]
    intro b hb
    obtain ⟨_, hgb⟩ := (eval_next_eq_some_iff g t b).mp hb
    have hs := h h1
    rw [sat_wget_iff] at hs
    have hs2 := hs a hfa
    rw [sat_wget_iff] at hs2
    exact (TraceSet.sat_const_iff t (R a b)).mpr ((TraceSet.sat_const_iff _ (R a b)).mp (hs2 b hgb))
  · intro h h1
    rw [sat_wget_iff]
    intro a hfa
    rw [sat_wget_iff]
    intro b hgb
    have hs2 := h a ((eval_next_eq_some_iff f t a).mpr ⟨h1, hfa⟩)
    rw [sat_wget_iff] at hs2
    exact (TraceSet.sat_const_iff _ (R a b)).mpr
      ((TraceSet.sat_const_iff t (R a b)).mp
        (hs2 b ((eval_next_eq_some_iff g t b).mpr ⟨h1, hgb⟩)))

end TraceFun

end Papers.arxiv_2507_01780
