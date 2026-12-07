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
# Embeddings of LTL and LTLf into LeanLTL

Formalizes the syntax, standalone semantics, LeanLTL translations, and equisatisfiability theorems
for both infinite-trace LTL and finite-trace LTLf from Sections 2 and 4 (`\label{sec:evaluation}`,
Figure 2 `\label{fig:embedding_code}`) of Eric Vin, Kyle A. Miller, and Daniel J. Fremont,
*LeanLTL: A unifying framework for linear temporal logics in Lean* (`arXiv:2507.01780`).

## Main definitions

* `Papers.arxiv_2507_01780.LTL.Var`, `LTL.Trace`, `LTL.Formula`, `LTL.sat`, `LTL.satOmega`,
  `LTL.toLeanLTL`: infinite-trace LTL syntax, semantics (both via `LTL.Trace` and directly on
  `Cslib.ωSequence`), and embedding into `TraceSet`.
* `Papers.arxiv_2507_01780.LTLf.Var`, `LTLf.Trace`, `LTLf.Formula`, `LTLf.sat`, `LTLf.satList`,
  `LTLf.toLeanLTL`: finite-trace LTLf syntax (with both strong next `Xˢ` and weak next `Xʷ`),
  semantics (both via `LTLf.Trace` and directly on nonempty `List σ`), and embedding into
  `TraceSet`.

## Main results

* `Papers.arxiv_2507_01780.LTL.equisat`: `LTL.sat t f ↔ (t.trace ⊨ LTL.toLeanLTL f)` (Figure 2).
* `Papers.arxiv_2507_01780.LTL.satOmega_iff_toLeanLTL`: non-circular equivalence between
  standard `Cslib.ωSequence` LTL semantics and `TraceSet` satisfaction.
* `Papers.arxiv_2507_01780.LTLf.equisat`: `LTLf.sat t f ↔ (t.trace ⊨ LTLf.toLeanLTL f)`
  (Section 4).
* `Papers.arxiv_2507_01780.LTLf.satList_iff_toLeanLTL`: non-circular equivalence between
  standard nonempty-list LTLf semantics and `TraceSet` satisfaction.
* `Papers.arxiv_2507_01780.LTLf.sat_wnext_iff_snext_or_not_snext_top`:
  $\mathrm{X}^w p \leftrightarrow (\mathrm{X}^s p) \lor \neg \mathrm{X}^s \top$ (Section 2).
-/

public section

namespace Papers.arxiv_2507_01780

/-! ### Infinite-Trace LTL Embedding (Figure 2) -/

namespace LTL

/-- Atomic state predicate in LTL (matches `def Var (σ : Type*) := σ → Prop` in Figure 2). -/
abbrev Var (σ : Type*) := σ → Prop

/-- An infinite trace for standard LTL (matches `structure Trace` in Figure 2 of
`arXiv:2507.01780`). -/
structure Trace (σ : Type*) where
  /-- Underlying LeanLTL trace. -/
  trace : Papers.arxiv_2507_01780.Trace σ
  /-- Proof that the trace is infinite. -/
  infinite : trace.Infinite

namespace Trace

variable {σ : Type*}

/-- Two infinite LTL traces are equal iff their underlying traces are equal. -/
@[ext]
theorem ext {t₁ t₂ : LTL.Trace σ} (h : t₁.trace = t₂.trace) : t₁ = t₂ := by
  cases t₁
  cases t₂
  cases h
  rfl

/-- Shift an infinite LTL trace forward by `k` steps. -/
def shift (t : LTL.Trace σ) (k : ℕ) : LTL.Trace σ where
  trace := t.trace.shift k (t.trace.lt_length_of_infinite t.infinite k)
  infinite := (t.trace.shift_infinite_iff k _).mpr t.infinite

/-- Convert a `Cslib.ωSequence σ` into an `LTL.Trace σ`. -/
def ofOmegaSequence (s : Cslib.ωSequence σ) : LTL.Trace σ where
  trace := Papers.arxiv_2507_01780.Trace.ofOmegaSequence s
  infinite := Papers.arxiv_2507_01780.Trace.ofOmegaSequence_infinite s

/-- Convert an `LTL.Trace σ` into a `Cslib.ωSequence σ`. -/
def toOmegaSequence (t : LTL.Trace σ) : Cslib.ωSequence σ :=
  t.trace.toOmegaSequence t.infinite

/-- Equivalence between `LTL.Trace σ` and `Cslib.ωSequence σ`. -/
def equivOmegaSequence (σ : Type*) : LTL.Trace σ ≃ Cslib.ωSequence σ where
  toFun t := t.toOmegaSequence
  invFun s := ofOmegaSequence s
  left_inv t := by
    apply LTL.Trace.ext
    exact Papers.arxiv_2507_01780.Trace.ofOmegaSequence_toOmegaSequence t.trace t.infinite
  right_inv s :=
    Papers.arxiv_2507_01780.Trace.toOmegaSequence_ofOmegaSequence s

/-- Underlying trace of `t.shift k`. -/
@[simp]
theorem shift_trace (t : LTL.Trace σ) (k : ℕ) :
    (t.shift k).trace = t.trace.shift k (t.trace.lt_length_of_infinite t.infinite k) := by
  rfl

/-- Underlying trace of `ofOmegaSequence s`. -/
@[simp]
theorem ofOmegaSequence_trace (s : Cslib.ωSequence σ) :
    (ofOmegaSequence s).trace = Papers.arxiv_2507_01780.Trace.ofOmegaSequence s := by
  rfl

end Trace

/-- Inductive syntax of LTL formulas (matches Figure 2 of `arXiv:2507.01780`, with `untilOp`
for $\mathcal{U}$). -/
inductive Formula (σ : Type*) where
  /-- Atomic state proposition. -/
  | var (v : Var σ)
  /-- Logical negation `¬ f`. -/
  | not (f : Formula σ)
  /-- Logical disjunction `f₁ ∨ f₂`. -/
  | or (f₁ f₂ : Formula σ)
  /-- Next operator `X f`. -/
  | next (f : Formula σ)
  /-- Until operator `f₁ U f₂`. -/
  | untilOp (f₁ f₂ : Formula σ)

namespace Formula

variable {σ : Type*}

/-- Derived constant true `⊤`. -/
def top : Formula σ :=
  .var fun _ ↦ True

/-- Derived constant false `⊥`. -/
def bot : Formula σ :=
  .not top

/-- Derived conjunction `f₁ ∧ f₂ := ¬ (¬ f₁ ∨ ¬ f₂)`. -/
def and (f₁ f₂ : Formula σ) : Formula σ :=
  .not (.or (.not f₁) (.not f₂))

/-- Derived implication `f₁ → f₂ := ¬ f₁ ∨ f₂`. -/
def imp (f₁ f₂ : Formula σ) : Formula σ :=
  .or (.not f₁) f₂

/-- Derived finally / eventually `F f := ⊤ U f`. -/
def eventually (f : Formula σ) : Formula σ :=
  .untilOp top f

/-- Derived globally / always `G f := ¬ F ¬ f`. -/
def globally (f : Formula σ) : Formula σ :=
  .not (eventually (.not f))

/-- Derived release `f₁ R f₂ := ¬ (¬ f₂ U ¬ f₁)` under the Section 2 convention. -/
def release (f₁ f₂ : Formula σ) : Formula σ :=
  .not (.untilOp (.not f₂) (.not f₁))

end Formula

/-- Direct LTL satisfaction on `LTL.Trace σ` (Figure 2 of `arXiv:2507.01780`). -/
def sat {σ : Type*} (t : LTL.Trace σ) : Formula σ → Prop
  | .var v => v t.trace.head
  | .not f => ¬ sat t f
  | .or f₁ f₂ => sat t f₁ ∨ sat t f₂
  | .next f => sat (t.shift 1) f
  | .untilOp f₁ f₂ => ∃ k : ℕ, sat (t.shift k) f₂ ∧ ∀ j < k, sat (t.shift j) f₁

/-- Standalone LTL semantics directly on `Cslib.ωSequence σ` at timestep `i : ℕ`,
independent of `LeanLTL.Trace` and `TraceSet`. -/
def satOmega {σ : Type*} (s : Cslib.ωSequence σ) (i : ℕ) : Formula σ → Prop
  | .var v => v (s i)
  | .not f => ¬ satOmega s i f
  | .or f₁ f₂ => satOmega s i f₁ ∨ satOmega s i f₂
  | .next f => satOmega s (i + 1) f
  | .untilOp f₁ f₂ =>
    ∃ k : ℕ, i ≤ k ∧ satOmega s k f₂ ∧ ∀ j : ℕ, i ≤ j → j < k → satOmega s j f₁

/-- Translation of an LTL formula into a LeanLTL `TraceSet` (Figure 2 of `arXiv:2507.01780`). -/
def toLeanLTL {σ : Type*} : Formula σ → TraceSet σ
  | .var v => TraceSet.of v
  | .not f => (toLeanLTL f).not
  | .or f₁ f₂ => (toLeanLTL f₁).or (toLeanLTL f₂)
  | .next f => (toLeanLTL f).snext
  | .untilOp f₁ f₂ => (toLeanLTL f₁).untilOp (toLeanLTL f₂)

/-- Alternative translation using weak next `Xʷ` instead of strong next `Xˢ`. -/
def toLeanLTLWeak {σ : Type*} : Formula σ → TraceSet σ
  | .var v => TraceSet.of v
  | .not f => (toLeanLTLWeak f).not
  | .or f₁ f₂ => (toLeanLTLWeak f₁).or (toLeanLTLWeak f₂)
  | .next f => (toLeanLTLWeak f).wnext
  | .untilOp f₁ f₂ => (toLeanLTLWeak f₁).untilOp (toLeanLTLWeak f₂)

/-- Equisatisfiability of LTL with its LeanLTL embedding (Figure 2, `theorem equisat`, of
`arXiv:2507.01780`). -/
theorem equisat {σ : Type*} (f : Formula σ) (t : LTL.Trace σ) :
    sat t f ↔ (t.trace ⊨ toLeanLTL f) := by
  induction f generalizing t with
  | var v =>
    unfold sat toLeanLTL
    rw [TraceSet.sat_of_iff]
  | not f ih =>
    unfold sat toLeanLTL
    rw [TraceSet.sat_not_iff, ih t]
  | or f₁ f₂ ih₁ ih₂ =>
    unfold sat toLeanLTL
    rw [TraceSet.sat_or_iff, ih₁ t, ih₂ t]
  | next f ih =>
    unfold sat toLeanLTL
    rw [TraceSet.sat_snext_of_infinite_iff t.infinite, ih (t.shift 1), Trace.shift_trace]
  | untilOp f₁ f₂ ih₁ ih₂ =>
    unfold sat toLeanLTL
    rw [TraceSet.sat_untilOp_of_infinite_iff t.infinite]
    constructor
    · rintro ⟨k, hk, hj⟩
      refine ⟨k, ?_, ?_⟩
      · simpa only [Trace.shift_trace] using (ih₂ (t.shift k)).mp hk
      · intro j hjk
        simpa only [Trace.shift_trace] using (ih₁ (t.shift j)).mp (hj j hjk)
    · rintro ⟨k, hk, hj⟩
      refine ⟨k, ?_, ?_⟩
      · exact (ih₂ (t.shift k)).mpr (by simpa only [Trace.shift_trace] using hk)
      · intro j hjk
        exact (ih₁ (t.shift j)).mpr (by simpa only [Trace.shift_trace] using hj j hjk)

/-- On infinite traces, translating `next` via `wnext` is equally equisatisfiable. -/
theorem equisat_weak {σ : Type*} (f : Formula σ) (t : LTL.Trace σ) :
    sat t f ↔ (t.trace ⊨ toLeanLTLWeak f) := by
  induction f generalizing t with
  | var v =>
    unfold sat toLeanLTLWeak
    rw [TraceSet.sat_of_iff]
  | not f ih =>
    unfold sat toLeanLTLWeak
    rw [TraceSet.sat_not_iff, ih t]
  | or f₁ f₂ ih₁ ih₂ =>
    unfold sat toLeanLTLWeak
    rw [TraceSet.sat_or_iff, ih₁ t, ih₂ t]
  | next f ih =>
    unfold sat toLeanLTLWeak
    rw [TraceSet.sat_wnext_of_infinite_iff t.infinite, ih (t.shift 1), Trace.shift_trace]
  | untilOp f₁ f₂ ih₁ ih₂ =>
    unfold sat toLeanLTLWeak
    rw [TraceSet.sat_untilOp_of_infinite_iff t.infinite]
    constructor
    · rintro ⟨k, hk, hj⟩
      refine ⟨k, ?_, ?_⟩
      · simpa only [Trace.shift_trace] using (ih₂ (t.shift k)).mp hk
      · intro j hjk
        simpa only [Trace.shift_trace] using (ih₁ (t.shift j)).mp (hj j hjk)
    · rintro ⟨k, hk, hj⟩
      refine ⟨k, ?_, ?_⟩
      · exact (ih₂ (t.shift k)).mpr (by simpa only [Trace.shift_trace] using hk)
      · intro j hjk
        exact (ih₁ (t.shift j)).mpr (by simpa only [Trace.shift_trace] using hj j hjk)

private lemma ofOmegaSequence_drop_shift {σ : Type*} (s : Cslib.ωSequence σ) (k m : ℕ) :
    (Trace.ofOmegaSequence (s.drop k)).shift m =
      Trace.ofOmegaSequence (s.drop (k + m)) := by
  apply Trace.ext
  rw [Trace.shift_trace]
  apply Papers.arxiv_2507_01780.Trace.ext
  intro i
  rw [Papers.arxiv_2507_01780.Trace.shift_toFun?, Trace.ofOmegaSequence_trace,
    Trace.ofOmegaSequence_trace, Papers.arxiv_2507_01780.Trace.ofOmegaSequence_toFun?,
    Papers.arxiv_2507_01780.Trace.ofOmegaSequence_toFun?]
  change some (s ((m + i) + k)) = some (s (i + (k + m)))
  congr 1
  congr 1
  omega

private lemma satOmega_drop_iff {σ : Type*} (f : Formula σ) (s : Cslib.ωSequence σ) (k : ℕ) :
    satOmega s k f ↔ sat (Trace.ofOmegaSequence (s.drop k)) f := by
  induction f generalizing k with
  | var v =>
    unfold satOmega sat
    rw [Trace.ofOmegaSequence_trace, Papers.arxiv_2507_01780.Trace.ofOmegaSequence_head]
    change v (s k) ↔ v (s (0 + k))
    rw [Nat.zero_add]
  | not f ih =>
    unfold satOmega sat
    rw [ih k]
  | or f₁ f₂ ih₁ ih₂ =>
    unfold satOmega sat
    rw [ih₁ k, ih₂ k]
  | next f ih =>
    unfold satOmega sat
    rw [ofOmegaSequence_drop_shift s k 1, ih (k + 1)]
  | untilOp f₁ f₂ ih₁ ih₂ =>
    unfold satOmega sat
    constructor
    · rintro ⟨m, hkm, hm2, hm1⟩
      refine ⟨m - k, ?_, ?_⟩
      · rw [ofOmegaSequence_drop_shift s k (m - k), Nat.add_sub_cancel' hkm]
        exact (ih₂ m).mp hm2
      · intro j hjm
        rw [ofOmegaSequence_drop_shift s k j]
        exact (ih₁ (k + j)).mp (hm1 (k + j) (Nat.le_add_right k j) (by omega))
    · rintro ⟨d, hd2, hd1⟩
      refine ⟨k + d, Nat.le_add_right k d, ?_, ?_⟩
      · rw [ofOmegaSequence_drop_shift s k d] at hd2
        exact (ih₂ (k + d)).mpr hd2
      · intro j hkj hjd
        have hjlt : j - k < d := by omega
        have h := hd1 (j - k) hjlt
        rw [ofOmegaSequence_drop_shift s k (j - k), Nat.add_sub_cancel' hkj] at h
        exact (ih₁ j).mpr h

/-- Non-circular bridge: standard `Cslib.ωSequence`-indexed LTL semantics at timestep `0` agrees
with LeanLTL `TraceSet` satisfaction. -/
theorem satOmega_iff_toLeanLTL {σ : Type*} (f : Formula σ) (s : Cslib.ωSequence σ) :
    satOmega s 0 f ↔
      (Papers.arxiv_2507_01780.Trace.ofOmegaSequence s ⊨ toLeanLTL f) := by
  have hdrop : s.drop 0 = s := by
    cases s with
    | mk g =>
      congr
  rw [satOmega_drop_iff f s 0, hdrop, equisat, Trace.ofOmegaSequence_trace]

/-- Derived `eventually` translates semantically to `TraceSet.eventually`. -/
theorem toLeanLTL_eventually {σ : Type*} (f : Formula σ) :
    toLeanLTL (Formula.eventually f) = (toLeanLTL f).eventually := by
  change (TraceSet.of fun _ : σ ↦ True).untilOp (toLeanLTL f) = (toLeanLTL f).eventually
  rw [TraceSet.eventually_eq_ttrue_untilOp]
  have htop : TraceSet.of (fun _ : σ ↦ True) = TraceSet.ttrue := by
    apply TraceSet.ext
    intro t
    rw [TraceSet.sat_of_iff, TraceSet.sat_ttrue_iff]
  rw [htop]

/-- Derived `globally` translates semantically to `TraceSet.globally`. -/
theorem toLeanLTL_globally {σ : Type*} (f : Formula σ) :
    toLeanLTL (Formula.globally f) = (toLeanLTL f).globally := by
  unfold Formula.globally
  change (toLeanLTL (Formula.eventually (.not f))).not = _
  rw [toLeanLTL_eventually, TraceSet.globally_eq_not_eventually_not]
  rfl

/-- Derived `release` translates semantically to `TraceSet.release`. -/
theorem toLeanLTL_release {σ : Type*} (f₁ f₂ : Formula σ) :
    toLeanLTL (Formula.release f₁ f₂) = (toLeanLTL f₁).release (toLeanLTL f₂) := by
  unfold Formula.release
  rw [TraceSet.release_eq_not_untilOp_not]
  rfl

/-- Concrete non-vacuity witness for `LTL.equisat` on an alternating `ℕ`-valued `ωSequence`. -/
theorem equisat_nonvacuous :
    let s : Cslib.ωSequence ℕ := ⟨fun k ↦ k % 2⟩
    let f : Formula ℕ := Formula.untilOp (.var (· = 0)) (.var (· = 1))
    satOmega s 0 f ∧ (Papers.arxiv_2507_01780.Trace.ofOmegaSequence s ⊨ toLeanLTL f) := by
  dsimp only
  have h : satOmega (⟨fun k ↦ k % 2⟩ : Cslib.ωSequence ℕ) 0
      (Formula.untilOp (.var (· = 0)) (.var (· = 1))) := by
    refine ⟨1, Nat.zero_le 1, rfl, ?_⟩
    intro j _ hj
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  exact ⟨h, (satOmega_iff_toLeanLTL _ _).mp h⟩

end LTL

/-! ### Finite-Trace LTLf Embedding (Section 4) -/

namespace LTLf

/-- Atomic state predicate in LTLf. -/
abbrev Var (σ : Type*) := σ → Prop

/-- A nonempty finite trace for LTLf (De Giacomo & Vardi 2013; Section 4 of `arXiv:2507.01780`). -/
structure Trace (σ : Type*) where
  /-- Underlying LeanLTL trace. -/
  trace : Papers.arxiv_2507_01780.Trace σ
  /-- Proof that the trace is finite. -/
  finite : trace.Finite

namespace Trace

variable {σ : Type*}

/-- Two finite LTLf traces are equal iff their underlying traces are equal. -/
@[ext]
theorem ext {t₁ t₂ : LTLf.Trace σ} (h : t₁.trace = t₂.trace) : t₁ = t₂ := by
  cases t₁
  cases t₂
  cases h
  rfl

/-- Shift a finite LTLf trace forward by `k < t.trace.length`. -/
def shift (t : LTLf.Trace σ) (k : ℕ) (hk : (k : ℕ∞) < t.trace.length) : LTLf.Trace σ where
  trace := t.trace.shift k hk
  finite := (t.trace.shift_finite_iff k hk).mpr t.finite

/-- Construct an `LTLf.Trace σ` from a nonempty list. -/
def ofList (l : List σ) (hl : l ≠ []) : LTLf.Trace σ where
  trace := Papers.arxiv_2507_01780.Trace.ofList l hl
  finite := Papers.arxiv_2507_01780.Trace.ofList_finite l hl

/-- Convert an `LTLf.Trace σ` to its underlying nonempty list. -/
def toList (t : LTLf.Trace σ) : List σ :=
  t.trace.toList t.finite

/-- Equivalence between `LTLf.Trace σ` and nonempty lists `{ l : List σ // l ≠ [] }`. -/
def equivNonemptyList (σ : Type*) : LTLf.Trace σ ≃ { l : List σ // l ≠ [] } where
  toFun t := ⟨t.toList, t.trace.toList_ne_nil t.finite⟩
  invFun l := ofList l.1 l.2
  left_inv t := by
    apply LTLf.Trace.ext
    exact Papers.arxiv_2507_01780.Trace.ofList_toList t.trace t.finite
  right_inv l := by
    apply Subtype.ext
    exact Papers.arxiv_2507_01780.Trace.toList_ofList l.1 l.2

/-- Underlying trace of `t.shift k hk`. -/
@[simp]
theorem shift_trace (t : LTLf.Trace σ) (k : ℕ) (hk : (k : ℕ∞) < t.trace.length) :
    (t.shift k hk).trace = t.trace.shift k hk := by
  rfl

/-- Underlying trace of `ofList l hl`. -/
@[simp]
theorem ofList_trace (l : List σ) (hl : l ≠ []) :
    (ofList l hl).trace = Papers.arxiv_2507_01780.Trace.ofList l hl := by
  rfl

end Trace

/-- Inductive syntax of LTLf formulas with both strong next (`snext`, $\mathrm{X}^s$) and weak
next (`wnext`, $\mathrm{X}^w$), matching Sections 2 and 4 of `arXiv:2507.01780`. -/
inductive Formula (σ : Type*) where
  /-- Atomic state proposition. -/
  | var (v : Var σ)
  /-- Logical negation `¬ f`. -/
  | not (f : Formula σ)
  /-- Logical disjunction `f₁ ∨ f₂`. -/
  | or (f₁ f₂ : Formula σ)
  /-- Strong next `Xˢ f` (false at the final state). -/
  | snext (f : Formula σ)
  /-- Weak next `Xʷ f` (true at the final state). -/
  | wnext (f : Formula σ)
  /-- Until `f₁ U f₂`. -/
  | untilOp (f₁ f₂ : Formula σ)

namespace Formula

variable {σ : Type*}

/-- Derived constant true `⊤`. -/
def top : Formula σ :=
  .var fun _ ↦ True

/-- Derived constant false `⊥`. -/
def bot : Formula σ :=
  .not top

/-- Derived conjunction `f₁ ∧ f₂`. -/
def and (f₁ f₂ : Formula σ) : Formula σ :=
  .not (.or (.not f₁) (.not f₂))

/-- Derived implication `f₁ → f₂`. -/
def imp (f₁ f₂ : Formula σ) : Formula σ :=
  .or (.not f₁) f₂

/-- Derived finally / eventually `F f := ⊤ U f`. -/
def eventually (f : Formula σ) : Formula σ :=
  .untilOp top f

/-- Derived globally / always `G f := ¬ F ¬ f`. -/
def globally (f : Formula σ) : Formula σ :=
  .not (eventually (.not f))

/-- Derived release `f₁ R f₂ := ¬ (¬ f₂ U ¬ f₁)` under the Section 2 convention. -/
def release (f₁ f₂ : Formula σ) : Formula σ :=
  .not (.untilOp (.not f₂) (.not f₁))

end Formula

/-- Direct LTLf satisfaction on `LTLf.Trace σ` (Section 4 of `arXiv:2507.01780`). -/
def sat {σ : Type*} (t : LTLf.Trace σ) : Formula σ → Prop
  | .var v => v t.trace.head
  | .not f => ¬ sat t f
  | .or f₁ f₂ => sat t f₁ ∨ sat t f₂
  | .snext f => ∃ h1 : ((1 : ℕ) : ℕ∞) < t.trace.length, sat (t.shift 1 h1) f
  | .wnext f => ∀ h1 : ((1 : ℕ) : ℕ∞) < t.trace.length, sat (t.shift 1 h1) f
  | .untilOp f₁ f₂ =>
    ∃ (k : ℕ) (hk : (k : ℕ∞) < t.trace.length),
      sat (t.shift k hk) f₂ ∧
      ∀ (j : ℕ) (hj : j < k),
        sat (t.shift j (lt_trans (ENat.natCast_lt_natCast.mpr hj) hk)) f₁

/-- Standalone De Giacomo–Vardi LTLf semantics directly on finite lists `l : List σ` at position
`i < l.length`, independent of `LeanLTL.Trace` and `TraceSet`. -/
def satList {σ : Type*} (l : List σ) (i : ℕ) (hi : i < l.length) : Formula σ → Prop
  | .var v => v l[i]
  | .not f => ¬ satList l i hi f
  | .or f₁ f₂ => satList l i hi f₁ ∨ satList l i hi f₂
  | .snext f => ∃ h1 : i + 1 < l.length, satList l (i + 1) h1 f
  | .wnext f => ∀ h1 : i + 1 < l.length, satList l (i + 1) h1 f
  | .untilOp f₁ f₂ =>
    ∃ (k : ℕ) (hk : k < l.length),
      i ≤ k ∧ satList l k hk f₂ ∧
      ∀ (j : ℕ) (_ : i ≤ j) (hjk : j < k), satList l j (Nat.lt_trans hjk hk) f₁

/-- Translation of an LTLf formula into a LeanLTL `TraceSet` (Section 4 of `arXiv:2507.01780`). -/
def toLeanLTL {σ : Type*} : Formula σ → TraceSet σ
  | .var v => TraceSet.of v
  | .not f => (toLeanLTL f).not
  | .or f₁ f₂ => (toLeanLTL f₁).or (toLeanLTL f₂)
  | .snext f => (toLeanLTL f).snext
  | .wnext f => (toLeanLTL f).wnext
  | .untilOp f₁ f₂ => (toLeanLTL f₁).untilOp (toLeanLTL f₂)

/-- Equisatisfiability of LTLf with its LeanLTL embedding (Section 4 of `arXiv:2507.01780`). -/
theorem equisat {σ : Type*} (f : Formula σ) (t : LTLf.Trace σ) :
    sat t f ↔ (t.trace ⊨ toLeanLTL f) := by
  induction f generalizing t with
  | var v =>
    unfold sat toLeanLTL
    rw [TraceSet.sat_of_iff]
  | not f ih =>
    unfold sat toLeanLTL
    rw [TraceSet.sat_not_iff, ih t]
  | or f₁ f₂ ih₁ ih₂ =>
    unfold sat toLeanLTL
    rw [TraceSet.sat_or_iff, ih₁ t, ih₂ t]
  | snext f ih =>
    unfold sat toLeanLTL
    rw [TraceSet.sat_snext_iff]
    constructor
    · rintro ⟨h1, hs⟩
      exact ⟨h1, (ih (t.shift 1 h1)).mp hs⟩
    · rintro ⟨h1, hs⟩
      exact ⟨h1, (ih (t.shift 1 h1)).mpr hs⟩
  | wnext f ih =>
    unfold sat toLeanLTL
    rw [TraceSet.sat_wnext_iff]
    constructor
    · intro h h1
      exact (ih (t.shift 1 h1)).mp (h h1)
    · intro h h1
      exact (ih (t.shift 1 h1)).mpr (h h1)
  | untilOp f₁ f₂ ih₁ ih₂ =>
    unfold sat toLeanLTL
    rw [TraceSet.sat_untilOp_iff]
    constructor
    · rintro ⟨k, hk, h2, h1⟩
      refine ⟨k, hk, (ih₂ (t.shift k hk)).mp h2, ?_⟩
      intro j hj
      exact (ih₁ (t.shift j (lt_trans (ENat.natCast_lt_natCast.mpr hj) hk))).mp (h1 j hj)
    · rintro ⟨k, hk, h2, h1⟩
      refine ⟨k, hk, (ih₂ (t.shift k hk)).mpr h2, ?_⟩
      intro j hj
      exact (ih₁ (t.shift j (lt_trans (ENat.natCast_lt_natCast.mpr hj) hk))).mpr (h1 j hj)

private lemma drop_ne_nil_of_lt {σ : Type*} {l : List σ} {i : ℕ} (hi : i < l.length) :
    l.drop i ≠ [] := by
  intro hnil
  have hlen : (l.drop i).length = 0 := by simp [hnil]
  rw [List.length_drop] at hlen
  omega

private lemma ofList_drop_shift {σ : Type*} (l : List σ) (i : ℕ) (hi : i < l.length)
    (k : ℕ) (hk : (k : ℕ∞) < (Trace.ofList (l.drop i) (drop_ne_nil_of_lt hi)).trace.length) :
    (Trace.ofList (l.drop i) (drop_ne_nil_of_lt hi)).shift k hk =
      Trace.ofList (l.drop (i + k)) (drop_ne_nil_of_lt (by
        rw [Trace.ofList_trace, Papers.arxiv_2507_01780.Trace.ofList_length,
          ENat.natCast_lt_natCast, List.length_drop] at hk
        omega)) := by
  apply Trace.ext
  rw [Trace.shift_trace]
  apply Papers.arxiv_2507_01780.Trace.ext
  intro j
  simp only [Papers.arxiv_2507_01780.Trace.shift_toFun?, Trace.ofList_trace,
    Papers.arxiv_2507_01780.Trace.ofList_toFun?, List.getElem?_drop, Nat.add_assoc]

private lemma satList_iff_sat_drop {σ : Type*} (f : Formula σ) (l : List σ)
    (i : ℕ) (hi : i < l.length) :
    satList l i hi f ↔ sat (Trace.ofList (l.drop i) (drop_ne_nil_of_lt hi)) f := by
  induction f generalizing i with
  | var v =>
    unfold satList sat
    rw [Trace.ofList_trace, Papers.arxiv_2507_01780.Trace.ofList_head]
    simp only [List.getElem_drop, Nat.add_zero]
  | not f ih =>
    unfold satList sat
    rw [ih i hi]
  | or f₁ f₂ ih₁ ih₂ =>
    unfold satList sat
    rw [ih₁ i hi, ih₂ i hi]
  | snext f ih =>
    unfold satList sat
    have hlen : ((1 : ℕ) : ℕ∞) < (Trace.ofList (l.drop i) (drop_ne_nil_of_lt hi)).trace.length ↔
        i + 1 < l.length := by
      rw [Trace.ofList_trace, Papers.arxiv_2507_01780.Trace.ofList_length,
        ENat.natCast_lt_natCast, List.length_drop]
      omega
    constructor
    · rintro ⟨h1, hs⟩
      have h1' := hlen.mpr h1
      refine ⟨h1', ?_⟩
      rw [ofList_drop_shift l i hi 1 h1']
      exact (ih (i + 1) h1).mp hs
    · rintro ⟨h1', hs⟩
      have h1 := hlen.mp h1'
      refine ⟨h1, ?_⟩
      rw [ofList_drop_shift l i hi 1 h1'] at hs
      exact (ih (i + 1) h1).mpr hs
  | wnext f ih =>
    unfold satList sat
    have hlen : ((1 : ℕ) : ℕ∞) < (Trace.ofList (l.drop i) (drop_ne_nil_of_lt hi)).trace.length ↔
        i + 1 < l.length := by
      rw [Trace.ofList_trace, Papers.arxiv_2507_01780.Trace.ofList_length,
        ENat.natCast_lt_natCast, List.length_drop]
      omega
    constructor
    · intro h h1'
      have h1 := hlen.mp h1'
      rw [ofList_drop_shift l i hi 1 h1']
      exact (ih (i + 1) h1).mp (h h1)
    · intro h h1
      have h1' := hlen.mpr h1
      have hs := h h1'
      rw [ofList_drop_shift l i hi 1 h1'] at hs
      exact (ih (i + 1) h1).mpr hs
  | untilOp f₁ f₂ ih₁ ih₂ =>
    unfold satList sat
    constructor
    · rintro ⟨k, hk, hik, h2, h1⟩
      have hd : ((k - i : ℕ) : ℕ∞) <
          (Trace.ofList (l.drop i) (drop_ne_nil_of_lt hi)).trace.length := by
        rw [Trace.ofList_trace, Papers.arxiv_2507_01780.Trace.ofList_length,
          ENat.natCast_lt_natCast, List.length_drop]
        omega
      refine ⟨k - i, hd, ?_, ?_⟩
      · rw [ofList_drop_shift l i hi (k - i) hd]
        have heq : i + (k - i) = k := Nat.add_sub_cancel' hik
        have hsat := (ih₂ k hk).mp h2
        simpa only [heq] using hsat
      · intro j hj
        rw [ofList_drop_shift l i hi j (lt_trans (ENat.natCast_lt_natCast.mpr hj) hd)]
        exact (ih₁ (i + j) (by omega)).mp (h1 (i + j) (Nat.le_add_right i j) (by omega))
    · rintro ⟨d, hd, h2, h1⟩
      have hlt : i + d < l.length := by
        rw [Trace.ofList_trace, Papers.arxiv_2507_01780.Trace.ofList_length,
          ENat.natCast_lt_natCast, List.length_drop] at hd
        omega
      refine ⟨i + d, hlt, Nat.le_add_right i d, ?_, ?_⟩
      · rw [ofList_drop_shift l i hi d hd] at h2
        exact (ih₂ (i + d) hlt).mpr h2
      · intro j hij hjd
        have hjlt : j - i < d := by omega
        have hs := h1 (j - i) hjlt
        rw [ofList_drop_shift l i hi (j - i)
          (lt_trans (ENat.natCast_lt_natCast.mpr hjlt) hd)] at hs
        have heq : i + (j - i) = j := Nat.add_sub_cancel' hij
        exact (ih₁ j (Nat.lt_trans hjd hlt)).mpr (by simpa only [heq] using hs)

/-- Non-circular bridge: standard finite-list LTLf semantics at index `0` agrees with LeanLTL
`TraceSet` satisfaction. -/
theorem satList_iff_toLeanLTL {σ : Type*} (f : Formula σ) (l : List σ) (hl : l ≠ []) :
    satList l 0 (List.length_pos_of_ne_nil hl) f ↔
      (Papers.arxiv_2507_01780.Trace.ofList l hl ⊨ toLeanLTL f) := by
  have h := satList_iff_sat_drop f l 0 (List.length_pos_of_ne_nil hl)
  simp only [List.drop_zero] at h
  rw [h, equisat, Trace.ofList_trace]

/-- Section 2 equivalence in LTLf: weak next `Xʷ f` is equivalent to `(Xˢ f) ∨ ¬ Xˢ ⊤`. -/
theorem sat_wnext_iff_snext_or_not_snext_top {σ : Type*} (t : LTLf.Trace σ) (f : Formula σ) :
    sat t (.wnext f) ↔ sat t (.or (.snext f) (.not (.snext .top))) := by
  rw [equisat, equisat]
  have htop : toLeanLTL (Formula.top (σ := σ)) = TraceSet.ttrue := by
    apply TraceSet.ext
    intro tr
    unfold Formula.top toLeanLTL
    rw [TraceSet.sat_of_iff, TraceSet.sat_ttrue_iff]
  change (t.trace ⊨ (toLeanLTL f).wnext) ↔
    (t.trace ⊨ (toLeanLTL f).snext.or (toLeanLTL (Formula.top (σ := σ))).snext.not)
  rw [htop, TraceSet.wnext_eq_snext_or_not_snext_ttrue]

/-- Derived `eventually` in LTLf translates semantically to `TraceSet.eventually`. -/
theorem toLeanLTL_eventually {σ : Type*} (f : Formula σ) :
    toLeanLTL (Formula.eventually f) = (toLeanLTL f).eventually := by
  change (TraceSet.of fun _ : σ ↦ True).untilOp (toLeanLTL f) = (toLeanLTL f).eventually
  rw [TraceSet.eventually_eq_ttrue_untilOp]
  have htop : TraceSet.of (fun _ : σ ↦ True) = TraceSet.ttrue := by
    apply TraceSet.ext
    intro tr
    rw [TraceSet.sat_of_iff, TraceSet.sat_ttrue_iff]
  rw [htop]

/-- Derived `globally` in LTLf translates semantically to `TraceSet.globally`. -/
theorem toLeanLTL_globally {σ : Type*} (f : Formula σ) :
    toLeanLTL (Formula.globally f) = (toLeanLTL f).globally := by
  unfold Formula.globally
  change (toLeanLTL (Formula.eventually (.not f))).not = _
  rw [toLeanLTL_eventually, TraceSet.globally_eq_not_eventually_not]
  rfl

/-- Derived `release` in LTLf translates semantically to `TraceSet.release`. -/
theorem toLeanLTL_release {σ : Type*} (f₁ f₂ : Formula σ) :
    toLeanLTL (Formula.release f₁ f₂) = (toLeanLTL f₁).release (toLeanLTL f₂) := by
  unfold Formula.release
  rw [TraceSet.release_eq_not_untilOp_not]
  rfl

/-- Concrete non-vacuity and strong/weak-next separation witness for `LTLf.equisat` on finite
traces `[0, 1]` and `[0]`. -/
theorem equisat_nonvacuous :
    let l₂ : List ℕ := [0, 1]
    let l₁ : List ℕ := [0]
    let fUntil : Formula ℕ := Formula.untilOp (.var (· = 0)) (.var (· = 1))
    satList l₂ 0 (by decide) fUntil ∧
      (Papers.arxiv_2507_01780.Trace.ofList l₂ (List.cons_ne_nil 0 [1]) ⊨ toLeanLTL fUntil) ∧
      ¬ satList l₁ 0 (by decide) (.snext .top) ∧
      satList l₁ 0 (by decide) (.wnext .bot) := by
  dsimp only
  have hU : satList [0, 1] 0 (by decide) (Formula.untilOp (.var (· = 0)) (.var (· = 1))) := by
    refine ⟨1, by decide, Nat.zero_le 1, rfl, ?_⟩
    intro j _ hj
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  refine ⟨hU, (satList_iff_toLeanLTL _ [0, 1] (List.cons_ne_nil 0 [1])).mp hU, ?_, ?_⟩
  · rintro ⟨h1, _⟩
    exact Nat.lt_irrefl 1 h1
  · intro h1
    exact False.elim (Nat.lt_irrefl 1 h1)

end LTLf

end Papers.arxiv_2507_01780
