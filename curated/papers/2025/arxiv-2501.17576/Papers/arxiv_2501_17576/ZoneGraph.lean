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

public import Papers.arxiv_2501_17576.Defs
public import Papers.arxiv_2501_17576.DistanceGraphOps
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# 1-ATA Zone Graph, Successor Computation (`lem:succ-zone`), and Soundness/Completeness

This module formalizes Section 4 and Appendix B of Patricia Bouyer, B Srivathsan, and Vaishnavi
Vishwanath, *"Model-checking real-time systems: revisiting the alternating automaton route"*
(`arXiv:2501.17576`):

## Main definitions

* `ZoneVar`, `Zone`, `ZoneNode`: symbolic zones over active variables `x_{q,i}` and inactive
  location sets `IA ⊆ {x_{q,0} | q ∈ Q}` (`main.tex:565-603`), together with `ZoneNode.SatConfig`,
  `ZoneNode.semantics`, `ZoneNode.init`, `ZoneNode.emptyConfigNode`, and `ZoneNode.IsAccepting`.
* `TargetChoice`, `zoneSuccG2`, `zoneSucc`, `ZoneGraph.Step`, `ZoneGraph.Reachable`: the 4-step
  symbolic zone successor computation (time elapse, guard intersection + canonicalization,
  reset & copy to fresh variables, canonicalization & projection onto new variables,
  `main.tex:630-722`).

## Main results

* **Lemma B.1 (`lem:succ-zone`, `main.tex:1427-1434`)**:
  - `succZone_complete`: exact completeness `S ⊆ ⟦(Z', IA')⟧`.
  - `succZone_sound_subset`: sharp subset soundness (every `γ' ∈ ⟦(Z', IA')⟧` contains a concrete
    successor `γ'₀ ⊆ γ'` from some `γ ∈ ⟦(Z, IA)⟧`).
  - `succZone_exact_of_consistent`: exact equality when the target tuple is collision-consistent on
    the underlying valuation.
  - (The concrete counterexample `succZone_literal_counterexample` lives in `ZoneGraphCex.lean`.)
* **Theorem B.2 (`thm:zonecas`, `main.tex:1459-1461`)**: `zoneGraph_sound_and_complete`, proving
  unconditionally that `A.Lang.Nonempty ↔ ∃ N, ZoneGraph.Reachable A (ZoneNode.init A.init) N ∧
  N.IsAccepting A`.
-/

public section

namespace Papers.arxiv_2501_17576

/-! ### Non-Negativity Distance Graph and Interval-to-Bound Conversion -/

namespace DistGraph

/-- Distance graph enforcing `0 ≤ v x` for every variable `x : V`. -/
def nonneg (V : Type*) : DistGraph V where
  weight x y := match x, y with
    | none, none => 0
    | some _, none => 0
    | _, _ => .infty

theorem nonneg_sat_iff {V : Type*} (v : V → ℝ) :
    (DistGraph.nonneg V).Sat v ↔ ∀ x, 0 ≤ v x := by
  rw [sat_iff]
  constructor
  · intro h x
    have hx := h (some x) none
    simp only [nonneg, evalVal_none, evalVal_some, Bound.sat_zero_iff] at hx
    linarith
  · intro h x y
    cases x with
    | none =>
      cases y with
      | none => simp [nonneg]
      | some _ => exact Bound.sat_infty _
    | some x₁ =>
      cases y with
      | none =>
        simp only [nonneg, evalVal_none, evalVal_some, Bound.sat_zero_iff]
        linarith [h x₁]
      | some _ => exact Bound.sat_infty _

end DistGraph

namespace Interval

/-- Lower-bound DBM weight encoding `I.lower ⋖ r` as `0 - r ⋖ -I.lower`. -/
def lowerBound (I : Interval) : Bound :=
  .finite (if I.lowerClosed then .le else .lt) (-(I.lower : ℤ))

/-- Upper-bound DBM weight encoding `r ⋖ I.upper` as `r - 0 ⋖ b` (or `∞` if unbounded). -/
def upperBound (I : Interval) : Bound :=
  match I.upper with
  | none => .infty
  | some (b, true) => .finite .le (b : ℤ)
  | some (b, false) => .finite .lt (b : ℤ)

theorem mem_iff_bounds (I : Interval) (r : ℝ) :
    I.mem r ↔ I.lowerBound.Sat (0 - r) ∧ I.upperBound.Sat (r - 0) := by
  rw [Interval.mem_iff]
  unfold lowerBound upperBound
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · cases hc : I.lowerClosed with
      | true =>
        simp only [hc, ↓reduceIte, Bound.sat_finite_le, Int.cast_neg, Int.cast_natCast] at hlo ⊢
        linarith
      | false =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte, Bound.sat_finite_lt, Int.cast_neg,
          Int.cast_natCast] at hlo ⊢
        linarith
    · cases hu : I.upper with
      | none => exact Bound.sat_infty _
      | some p =>
        rcases p with ⟨b, bc⟩
        rw [hu] at hhi
        cases bc with
        | true =>
          simp only [Bound.sat_finite_le, Int.cast_natCast]
          linarith
        | false =>
          simp only [Bound.sat_finite_lt, Int.cast_natCast]
          linarith
  · rintro ⟨hlo, hhi⟩
    constructor
    · cases hc : I.lowerClosed with
      | true =>
        simp only [hc, ↓reduceIte, Bound.sat_finite_le, Int.cast_neg, Int.cast_natCast] at hlo ⊢
        linarith
      | false =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte, Bound.sat_finite_lt, Int.cast_neg,
          Int.cast_natCast] at hlo ⊢
        linarith
    · cases hu : I.upper with
      | none => trivial
      | some p =>
        rcases p with ⟨b, bc⟩
        rw [hu] at hhi
        cases bc with
        | true =>
          simp only [Bound.sat_finite_le, Int.cast_natCast] at hhi
          linarith
        | false =>
          simp only [Bound.sat_finite_lt, Int.cast_natCast] at hhi
          linarith

end Interval

/-! ### Zone Variables, Zones, and Zone-Graph Nodes (`main.tex:565-603`) -/

/-- A zone variable `x_{q, i}` (`main.tex:566`), pairing a location `q` with a natural index `i`. -/
abbrev ZoneVar (Q : Type*) : Type _ := Q × ℕ

/-- A symbolic zone over a finite set of active variables `vars : Finset (ZoneVar Q)` represented
by a distance graph `graph`. All clock valuations are non-negative (`v x ≥ 0`). -/
structure Zone (Q : Type*) : Type _ where
  /-- Finite set `Var(Z)` of active zone variables. -/
  vars : Finset (ZoneVar Q)
  /-- Difference-bound matrix over `vars`. -/
  graph : DistGraph {x // x ∈ vars}

namespace Zone

variable {Q : Type*}

/-- Effective distance graph of `Z`, explicitly intersecting `Z.graph` with `x ≥ 0`. -/
def toDistGraph (Z : Zone Q) : DistGraph {x // x ∈ Z.vars} :=
  Z.graph.inter (DistGraph.nonneg _)

/-- Satisfaction of a zone `Z` by a real valuation `v : {x // x ∈ Z.vars} → ℝ`. -/
def SatVal (Z : Zone Q) (v : {x // x ∈ Z.vars} → ℝ) : Prop :=
  Z.toDistGraph.Sat v

theorem satVal_iff (Z : Zone Q) (v : {x // x ∈ Z.vars} → ℝ) :
    Z.SatVal v ↔ (∀ x, 0 ≤ v x) ∧ Z.graph.Sat v := by
  unfold SatVal toDistGraph
  rw [DistGraph.inter_sat_iff, DistGraph.nonneg_sat_iff, and_comm]

/-- Non-emptiness of a zone `Z`: existence of a non-negative real valuation satisfying `Z`. -/
@[expose] def IsNonempty (Z : Zone Q) : Prop :=
  ∃ v, Z.SatVal v

theorem isNonempty_iff_no_neg_cycle (Z : Zone Q) :
    Z.IsNonempty ↔ ¬ Z.toDistGraph.HasNegCycle := by
  rw [DistGraph.hasNegCycle_iff_semantics_empty]
  constructor
  · rintro ⟨v, hv⟩ hempty
    have hmem : v ∈ Z.toDistGraph.semantics := (DistGraph.mem_semantics_iff _ _).2 hv
    rw [hempty] at hmem
    exact hmem
  · intro hne
    obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.2 hne
    exact ⟨v, (DistGraph.mem_semantics_iff _ _).1 hv⟩

end Zone

/-- A node `(Z, IA)` of the 1-ATA zone graph (`main.tex:578-586`): an active zone `Z` paired with
a finite set `IA` of locations currently carrying deactivated clocks `x_{q,0}`. -/
structure ZoneNode (Q : Type*) : Type _ where
  /-- Active zone `Z`. -/
  zone : Zone Q
  /-- Set of inactive locations `IA`. -/
  inactive : Finset Q

namespace ZoneNode

variable {Q α : Type*}

/-- Satisfaction `γ ⊨ (Z, IA)` of a zone node by a concrete 1-ATA configuration
(`main.tex:589-595`). There is a valuation `hAct` of `Z`'s active variables (automatically
non-negative) such that `γ` is precisely the image of `Var(Z)` under `x ↦ (loc x, hAct x)` together
with `(q, ⊥)` for `q ∈ IA`. -/
def SatConfig (N : ZoneNode Q) (γ : Config Q) : Prop :=
  ∃ (hAct : {x // x ∈ N.zone.vars} → NNReal),
    N.zone.SatVal (fun x ↦ (hAct x : ℝ)) ∧
    ∀ s : State Q, s ∈ γ ↔
      (∃ x : {x // x ∈ N.zone.vars}, s = (x.1.1, .active (hAct x))) ∨
      (∃ q ∈ N.inactive, s = (q, .inactive))

/-- Characterization of `ZoneNode.SatConfig`. -/
theorem satConfig_iff (N : ZoneNode Q) (γ : Config Q) :
    N.SatConfig γ ↔
      ∃ (hAct : {x // x ∈ N.zone.vars} → NNReal),
        N.zone.SatVal (fun x ↦ (hAct x : ℝ)) ∧
        ∀ s : State Q, s ∈ γ ↔
          (∃ x : {x // x ∈ N.zone.vars}, s = (x.1.1, .active (hAct x))) ∨
          (∃ q ∈ N.inactive, s = (q, .inactive)) := by rfl

/-- Semantics `⟦(Z, IA)⟧` of a zone node (`main.tex:597`). -/
def semantics (N : ZoneNode Q) : Set (Config Q) :=
  {γ | N.SatConfig γ}

@[simp]
theorem mem_semantics_iff (N : ZoneNode Q) (γ : Config Q) :
    γ ∈ N.semantics ↔ N.SatConfig γ := by rfl

/-- Exact equivalence between `SatConfig` and the paper's surjection definition
`h : Var(Z, IA) → γ` (`main.tex:590-595`). -/
theorem satConfig_iff_exists_surjection (N : ZoneNode Q) (γ : Config Q) :
    N.SatConfig γ ↔
      ∃ (h : ({x // x ∈ N.zone.vars} ⊕ {q // q ∈ N.inactive}) → {s : State Q // s ∈ γ}),
        Function.Surjective h ∧
        (∀ x, (h (.inl x)).1.1 = x.1.1) ∧
        (∀ q, (h (.inr q)).1 = (q.1, .inactive)) ∧
        ∃ v : {x // x ∈ N.zone.vars} → NNReal,
          (∀ x, (h (.inl x)).1.2 = .active (v x)) ∧
          N.zone.SatVal (fun x ↦ (v x : ℝ)) := by
  constructor
  · rintro ⟨hAct, hsat, hγ⟩
    let h : ({x // x ∈ N.zone.vars} ⊕ {q // q ∈ N.inactive}) → {s : State Q // s ∈ γ}
      | .inl x => ⟨(x.1.1, .active (hAct x)), (hγ _).2 (Or.inl ⟨x, rfl⟩)⟩
      | .inr q => ⟨(q.1, .inactive), (hγ _).2 (Or.inr ⟨q.1, q.2, rfl⟩)⟩
    refine ⟨h, ?_, fun _ ↦ rfl, fun _ ↦ rfl, hAct, fun _ ↦ rfl, hsat⟩
    rintro ⟨s, hs⟩
    rcases (hγ s).1 hs with ⟨x, rfl⟩ | ⟨q, hq, rfl⟩
    · exact ⟨.inl x, rfl⟩
    · exact ⟨.inr ⟨q, hq⟩, rfl⟩
  · rintro ⟨h, hsurj, hloc, hinact, v, hv, hsat⟩
    refine ⟨v, hsat, fun s ↦ ?_⟩
    constructor
    · intro hs
      obtain ⟨y, hy⟩ := hsurj ⟨s, hs⟩
      cases y with
      | inl x =>
        left
        refine ⟨x, ?_⟩
        have hEq : (h (.inl x)).1 = s := congrArg Subtype.val hy
        rw [← hEq]
        exact Prod.ext (hloc x) (hv x)
      | inr q =>
        right
        refine ⟨q.1, q.2, ?_⟩
        have hEq : (h (.inr q)).1 = s := congrArg Subtype.val hy
        rw [← hEq, hinact q]
    · rintro (⟨x, rfl⟩ | ⟨q, hq, rfl⟩)
      · have hEq : (h (.inl x)).1 = (x.1.1, .active (v x)) := Prod.ext (hloc x) (hv x)
        rw [← hEq]
        exact (h (.inl x)).2
      · have hEq : (h (.inr ⟨q, hq⟩)).1 = (q, .inactive) := hinact ⟨q, hq⟩
        rw [← hEq]
        exact (h (.inr ⟨q, hq⟩)).2

/-- Build the concrete configuration induced by a valuation `hAct` and inactive set `IA`. -/
noncomputable def configOf (N : ZoneNode Q) (hAct : {x // x ∈ N.zone.vars} → NNReal) :
    Config Q := by
  classical
  exact (N.zone.vars.attach.image fun x ↦ (x.1.1, .active (hAct x))) ∪
    (N.inactive.image fun q ↦ (q, .inactive))

theorem mem_configOf_iff (N : ZoneNode Q) (hAct : {x // x ∈ N.zone.vars} → NNReal)
    (s : State Q) :
    s ∈ N.configOf hAct ↔
      (∃ x : {x // x ∈ N.zone.vars}, s = (x.1.1, .active (hAct x))) ∨
      (∃ q ∈ N.inactive, s = (q, .inactive)) := by
  classical
  unfold configOf
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, eq_comm]

theorem configOf_mem_semantics {N : ZoneNode Q} {hAct : {x // x ∈ N.zone.vars} → NNReal}
    (hsat : N.zone.SatVal (fun x ↦ (hAct x : ℝ))) :
    N.configOf hAct ∈ N.semantics :=
  ⟨hAct, hsat, mem_configOf_iff N hAct⟩

theorem semantics_nonempty_iff (N : ZoneNode Q) :
    N.semantics.Nonempty ↔ N.zone.IsNonempty := by
  constructor
  · rintro ⟨γ, hAct, hsat, _⟩
    exact ⟨fun x ↦ (hAct x : ℝ), hsat⟩
  · rintro ⟨v, hv⟩
    have hvnn : ∀ x, 0 ≤ v x := ((Zone.satVal_iff N.zone v).1 hv).1
    let hAct : {x // x ∈ N.zone.vars} → NNReal := fun x ↦ ⟨v x, hvnn x⟩
    exact ⟨N.configOf hAct, configOf_mem_semantics hv⟩

/-- Acceptance condition for a zone node (`main.tex:716-718`): all locations appearing in
`Var(Z) ∪ IA` belong to `A.accepting`. In particular, the empty-configuration node is accepting. -/
def IsAccepting (A : OneATA Q α) (N : ZoneNode Q) : Prop :=
  (∀ x ∈ N.zone.vars, x.1 ∈ A.accepting) ∧ (∀ q ∈ N.inactive, q ∈ A.accepting)

/-- Characterization of `ZoneNode.IsAccepting`. -/
theorem isAccepting_iff (A : OneATA Q α) (N : ZoneNode Q) :
    N.IsAccepting A ↔
      (∀ x ∈ N.zone.vars, x.1 ∈ A.accepting) ∧ (∀ q ∈ N.inactive, q ∈ A.accepting) := by rfl

theorem isAccepting_iff_of_mem {A : OneATA Q α} {N : ZoneNode Q} {γ : Config Q}
    (hγ : γ ∈ N.semantics) :
    N.IsAccepting A ↔ Config.IsAccepting A.accepting γ := by
  rcases hγ with ⟨hAct, _, hmem⟩
  rw [Config.isAccepting_iff]
  constructor
  · rintro ⟨h1, h2⟩ s hs
    rcases (hmem s).1 hs with ⟨x, rfl⟩ | ⟨q, hq, rfl⟩
    · exact h1 x.1 x.2
    · exact h2 q hq
  · intro hacc
    refine ⟨fun x hx ↦ ?_, fun q hq ↦ ?_⟩
    · exact hacc (x.1, .active (hAct ⟨x, hx⟩)) ((hmem _).2 (Or.inl ⟨⟨x, hx⟩, rfl⟩))
    · exact hacc (q, .inactive) ((hmem _).2 (Or.inr ⟨q, hq, rfl⟩))

/-- The initial zone node `(Z₀, ∅)` with `Z₀ := (x_{q₀, 1} = 0)` (`main.tex:708-710`). -/
def init (q₀ : Q) : ZoneNode Q where
  zone :=
    { vars := {(q₀, 1)}
      graph := ⟨fun _ _ ↦ 0⟩ }
  inactive := ∅

@[simp]
theorem init_vars (q₀ : Q) : (ZoneNode.init q₀).zone.vars = {(q₀, 1)} := by rfl

@[simp]
theorem init_inactive (q₀ : Q) : (ZoneNode.init q₀).inactive = ∅ := by rfl

theorem init_satVal_zero (q₀ : Q) : (ZoneNode.init q₀).zone.SatVal (fun _ ↦ 0) := by
  rw [Zone.satVal_iff]
  refine ⟨fun _ ↦ le_rfl, (DistGraph.sat_iff _ _).2 fun x y ↦ ?_⟩
  cases x <;> cases y
  · rw [DistGraph.evalVal_none]; simp [init]
  · rw [DistGraph.evalVal_none, DistGraph.evalVal_some]; simp [init]
  · rw [DistGraph.evalVal_none, DistGraph.evalVal_some]; simp [init]
  · rw [DistGraph.evalVal_some, DistGraph.evalVal_some]; simp [init]

theorem init_isNonempty (q₀ : Q) : (ZoneNode.init q₀).zone.IsNonempty :=
  ⟨fun _ ↦ 0, init_satVal_zero q₀⟩

theorem mem_init_semantics_iff (q₀ : Q) (γ : Config Q) :
    γ ∈ (ZoneNode.init q₀).semantics ↔ γ = Config.init q₀ := by
  constructor
  · rintro ⟨hAct, hsat, hmem⟩
    ext s
    rw [hmem, Config.mem_init_iff]
    have hzero : ∀ x : {x // x ∈ (ZoneNode.init q₀).zone.vars}, hAct x = 0 := by
      intro x
      have hg := (DistGraph.sat_iff _ _).1 ((Zone.satVal_iff _ _).1 hsat).2 none (some x)
      rw [DistGraph.evalVal_none, DistGraph.evalVal_some] at hg
      simp only [init, sub_zero, Bound.sat_zero_iff] at hg
      exact NNReal.eq (le_antisymm hg (hAct x).coe_nonneg)
    constructor
    · rintro (⟨x, rfl⟩ | ⟨q, hq, _⟩)
      · have hx : x.1 = (q₀, 1) := Finset.mem_singleton.1 x.2
        rw [hzero x, hx]
      · exact False.elim (Finset.notMem_empty q hq)
    · rintro rfl
      left
      refine ⟨⟨(q₀, 1), Finset.mem_singleton_self _⟩, ?_⟩
      rw [hzero]
  · rintro rfl
    refine ⟨fun _ ↦ 0, init_satVal_zero q₀, fun s ↦ ?_⟩
    rw [Config.mem_init_iff]
    constructor
    · rintro rfl
      exact Or.inl ⟨⟨(q₀, 1), Finset.mem_singleton_self _⟩, rfl⟩
    · rintro (⟨x, rfl⟩ | ⟨q, hq, _⟩)
      · have hx : x.1 = (q₀, 1) := Finset.mem_singleton.1 x.2
        rw [hx]
      · exact False.elim (Finset.notMem_empty q hq)

/-- The special node `(Z_∅, ∅)` representing the empty configuration `{∅}` (`main.tex:554-558,
677-679, 710-718`). -/
def emptyConfigNode : ZoneNode Q where
  zone :=
    { vars := ∅
      graph := ⟨fun _ _ ↦ 0⟩ }
  inactive := ∅

theorem mem_emptyConfigNode_semantics_iff (γ : Config Q) :
    γ ∈ (emptyConfigNode : ZoneNode Q).semantics ↔ γ = ∅ := by
  constructor
  · rintro ⟨_, _, hmem⟩
    ext s
    rw [hmem]
    simp [emptyConfigNode]
  · rintro rfl
    refine ⟨fun x ↦ (Finset.notMem_empty x.1 x.2).elim, ?_, fun s ↦ by simp [emptyConfigNode]⟩
    rw [Zone.satVal_iff]
    refine ⟨fun x ↦ (Finset.notMem_empty x.1 x.2).elim, (DistGraph.sat_iff _ _).2 fun x y ↦ ?_⟩
    cases x with
    | none =>
      cases y with
      | none => simp [emptyConfigNode]
      | some y => exact (Finset.notMem_empty y.1 y.2).elim
    | some x => exact (Finset.notMem_empty x.1 x.2).elim

end ZoneNode

/-! ### 4-Step Symbolic Zone Successor Computation (`main.tex:630-706`) -/

/-- A choice of transition disjunct `C_j ∈ δ(q_j, a)` for every active variable in `Var(Z)` and
every inactive location in `IA` (`main.tex:635-638`). -/
structure TargetChoice {Q : Type*} (N : ZoneNode Q) : Type _ where
  /-- Disjunct chosen for each active zone variable. -/
  act : {x // x ∈ N.zone.vars} → Conjunct Q
  /-- Disjunct chosen for each inactive location. -/
  inact : {q // q ∈ N.inactive} → Conjunct Q

namespace TargetChoice

variable {Q α : Type*}

/-- Validity of a target choice for `(A, N, a)`: each chosen conjunct appears in `A.trans _ a` and
contains no `Atom.ff` (`main.tex:635-645`). -/
def IsValid (A : OneATA Q α) (N : ZoneNode Q) (a : α) (tgt : TargetChoice N) : Prop :=
  (∀ x, tgt.act x ∈ A.trans x.1.1 a) ∧
  (∀ q, tgt.inact q ∈ A.trans q.1 a) ∧
  (∀ x, Atom.ff ∉ tgt.act x) ∧
  (∀ q, Atom.ff ∉ tgt.inact q)

/-- Characterization of `TargetChoice.IsValid`. -/
theorem isValid_iff (A : OneATA Q α) (N : ZoneNode Q) (a : α) (tgt : TargetChoice N) :
    tgt.IsValid A N a ↔
      (∀ x, tgt.act x ∈ A.trans x.1.1 a) ∧
      (∀ q, tgt.inact q ∈ A.trans q.1 a) ∧
      (∀ x, Atom.ff ∉ tgt.act x) ∧
      (∀ q, Atom.ff ∉ tgt.inact q) := by rfl

end TargetChoice

section ZoneSucc

variable {Q α : Type*}

/-- Fold upper bounds of all `Atom.guard I` atoms in a conjunct `C`. -/
private def conjunctUpperBound (C : Conjunct Q) : Bound :=
  C.foldl (fun b at0 ↦ match at0 with | .guard I => min b I.upperBound | _ => b) .infty

/-- Fold lower bounds of all `Atom.guard I` atoms in a conjunct `C`. -/
private def conjunctLowerBound (C : Conjunct Q) : Bound :=
  C.foldl (fun b at0 ↦ match at0 with | .guard I => min b I.lowerBound | _ => b) .infty

/-- Generic satisfaction characterization for folding interval-guard bounds over a conjunct. -/
private theorem conjunctGuardBound_sat_iff (f : Interval → Bound) (C : Conjunct Q) (r : ℝ) :
    (C.foldl (fun (b : Bound) (at0 : Atom Q) ↦
      match at0 with | .guard I => min b (f I) | _ => b) Bound.infty).Sat r ↔
      ∀ I, Atom.guard I ∈ C → (f I).Sat r := by
  have aux : ∀ (acc : Bound) (l : List (Atom Q)),
      (l.foldl (fun (b : Bound) (at0 : Atom Q) ↦
        match at0 with | .guard I => min b (f I) | _ => b) acc).Sat r ↔
        acc.Sat r ∧ ∀ I, Atom.guard I ∈ l → (f I).Sat r := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldl_cons, ih, List.mem_cons]
      cases a with
      | guard I =>
        have hmin : (min acc (f I)).Sat r ↔ acc.Sat r ∧ (f I).Sat r := by
          rcases le_total acc (f I) with h | h
          · rw [min_eq_left h]; exact ⟨fun ha ↦ ⟨ha, Bound.sat_mono h ha⟩, And.left⟩
          · rw [min_eq_right h]; exact ⟨fun hb ↦ ⟨Bound.sat_mono h hb, hb⟩, And.right⟩
        rw [hmin]
        constructor
        · rintro ⟨⟨ha, hI⟩, hrest⟩
          refine ⟨ha, fun I' hmem ↦ ?_⟩
          rcases hmem with hEq | hmem
          · injection hEq with hEq; subst hEq; exact hI
          · exact hrest I' hmem
        · rintro ⟨ha, hall⟩
          exact ⟨⟨ha, hall I (Or.inl rfl)⟩, fun I' hmem ↦ hall I' (Or.inr hmem)⟩
      | _ =>
        constructor
        · rintro ⟨ha, hrest⟩
          refine ⟨ha, fun I' hmem ↦ ?_⟩
          rcases hmem with hEq | hmem
          · cases hEq
          · exact hrest I' hmem
        · rintro ⟨ha, hall⟩
          exact ⟨ha, fun I' hmem ↦ hall I' (Or.inr hmem)⟩
  simpa using aux .infty C

private theorem conjunctUpperBound_sat_iff (C : Conjunct Q) (r : ℝ) :
    (conjunctUpperBound C).Sat (r - 0) ↔ ∀ I, Atom.guard I ∈ C → I.upperBound.Sat (r - 0) :=
  conjunctGuardBound_sat_iff Interval.upperBound C (r - 0)

private theorem conjunctLowerBound_sat_iff (C : Conjunct Q) (r : ℝ) :
    (conjunctLowerBound C).Sat (0 - r) ↔ ∀ I, Atom.guard I ∈ C → I.lowerBound.Sat (0 - r) :=
  conjunctGuardBound_sat_iff Interval.lowerBound C (0 - r)

/-- Distance graph encoding all interval guards in `tgt.act`. -/
private def targetGuardGraph {N : ZoneNode Q} (tgt : TargetChoice N) :
    DistGraph {x // x ∈ N.zone.vars} where
  weight u v := match u, v with
    | none, some x => conjunctUpperBound (tgt.act x)
    | some x, none => conjunctLowerBound (tgt.act x)
    | _, _ => .infty

private theorem targetGuardGraph_sat_iff {N : ZoneNode Q} (tgt : TargetChoice N)
    (v : {x // x ∈ N.zone.vars} → ℝ) :
    (targetGuardGraph tgt).Sat v ↔
      ∀ x I, Atom.guard I ∈ tgt.act x → I.mem (v x) := by
  rw [DistGraph.sat_iff]
  constructor
  · intro h x I hI
    rw [Interval.mem_iff_bounds]
    have hlo := h (some x) none
    have hhi := h none (some x)
    simp only [targetGuardGraph, DistGraph.evalVal_none, DistGraph.evalVal_some] at hlo hhi
    exact ⟨(conjunctLowerBound_sat_iff _ _).1 hlo I hI,
      (conjunctUpperBound_sat_iff _ _).1 hhi I hI⟩
  · intro h u w
    cases u with
    | none =>
      cases w with
      | none => exact Bound.sat_infty _
      | some x =>
        simp only [targetGuardGraph, DistGraph.evalVal_none, DistGraph.evalVal_some]
        exact (conjunctUpperBound_sat_iff _ _).2 fun I hI ↦
          ((Interval.mem_iff_bounds I _).1 (h x I hI)).2
    | some x =>
      cases w with
      | none =>
        simp only [targetGuardGraph, DistGraph.evalVal_none, DistGraph.evalVal_some]
        exact (conjunctLowerBound_sat_iff _ _).2 fun I hI ↦
          ((Interval.mem_iff_bounds I _).1 (h x I hI)).1
      | some _ => exact Bound.sat_infty _

/-- Steps 1–2 of zone successor computation (`main.tex:650-670`): time elapse followed by guard
intersection and canonicalization (`Z₂`). -/
noncomputable def zoneSuccG2 (N : ZoneNode Q) (tgt : TargetChoice N) :
    DistGraph {x // x ∈ N.zone.vars} := by
  classical
  exact (N.zone.toDistGraph.canonicalize.timeElapse.inter (targetGuardGraph tgt)).canonicalize

theorem zoneSuccG2_sat_iff {N : ZoneNode Q} (hne : N.zone.IsNonempty) (tgt : TargetChoice N)
    (v : {x // x ∈ N.zone.vars} → ℝ) :
    (zoneSuccG2 N tgt).Sat v ↔
      (∃ (v₀ : {x // x ∈ N.zone.vars} → ℝ) (d : ℝ),
        0 ≤ d ∧ N.zone.SatVal v₀ ∧ ∀ x, v x = v₀ x + d) ∧
      ∀ x I, Atom.guard I ∈ tgt.act x → I.mem (v x) := by
  classical
  unfold zoneSuccG2
  have hno : ¬ N.zone.toDistGraph.HasNegCycle := (Zone.isNonempty_iff_no_neg_cycle N.zone).1 hne
  rw [DistGraph.canonicalize_sat_iff, DistGraph.inter_sat_iff,
    DistGraph.timeElapse_canonicalize_semantics _ hno, targetGuardGraph_sat_iff]
  rfl

/-- Deterministic enumeration of active variables `Var(Z)` into `Fin |Var(Z)|`, used to assign
fresh indices `≥ 2` for copied variables in Step 3 (`main.tex:689-692`). -/
private noncomputable def varEnum (N : ZoneNode Q) :
    {x // x ∈ N.zone.vars} ≃ Fin N.zone.vars.card := by
  classical
  exact (Fintype.equivFinOfCardEq (Fintype.card_coe N.zone.vars))

/-- Fresh index `≥ 2` associated with an old active variable `x`. -/
noncomputable def copyIdx (N : ZoneNode Q) (x : {x // x ∈ N.zone.vars}) : ℕ :=
  2 + (varEnum N x).1

theorem copyIdx_ne_one (N : ZoneNode Q) (x : {x // x ∈ N.zone.vars}) :
    copyIdx N x ≠ 1 := by
  unfold copyIdx; omega

theorem copyIdx_injective (N : ZoneNode Q) : Function.Injective (copyIdx N) := by
  intro x₁ x₂ h
  unfold copyIdx at h
  have hval : (varEnum N x₁).1 = (varEnum N x₂).1 := by omega
  exact (varEnum N).injective (Fin.ext hval)

/-- Reset locations produced by `tgt` (`x.q` atoms, assigned index `1`). -/
private noncomputable def resetLocs (N : ZoneNode Q) (tgt : TargetChoice N) : Finset Q := by
  classical
  let fromAct : Finset Q := N.zone.vars.attach.biUnion fun x ↦
    ((tgt.act x).filterMap fun | .resetLoc q => some q | _ => none).toFinset
  let fromInact : Finset Q := N.inactive.attach.biUnion fun q₀ ↦
    ((tgt.inact q₀).filterMap fun | .resetLoc q => some q | _ => none).toFinset
  exact fromAct ∪ fromInact

private theorem mem_resetLocs_iff (N : ZoneNode Q) (tgt : TargetChoice N) (q : Q) :
    q ∈ resetLocs N tgt ↔
      (∃ x : {x // x ∈ N.zone.vars}, Atom.resetLoc q ∈ tgt.act x) ∨
      (∃ q₀ : {q // q ∈ N.inactive}, Atom.resetLoc q ∈ tgt.inact q₀) := by
  classical
  unfold resetLocs
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach, true_and,
    List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro (⟨x, a, ha, hEq⟩ | ⟨q₀, a, ha, hEq⟩)
    · cases a <;> simp only [Option.some.injEq, reduceCtorEq] at hEq
      subst hEq; exact Or.inl ⟨x, ha⟩
    · cases a <;> simp only [Option.some.injEq, reduceCtorEq] at hEq
      subst hEq; exact Or.inr ⟨q₀, ha⟩
  · rintro (⟨x, hx⟩ | ⟨q₀, hq₀⟩)
    · exact Or.inl ⟨x, .resetLoc q, hx, rfl⟩
    · exact Or.inr ⟨q₀, .resetLoc q, hq₀, rfl⟩

/-- Copied active variables `(q, copyIdx N x)` produced by `.loc q ∈ tgt.act x`. -/
private noncomputable def copyVars (N : ZoneNode Q) (tgt : TargetChoice N) :
    Finset (ZoneVar Q) := by
  classical
  exact N.zone.vars.attach.biUnion fun x ↦
    ((tgt.act x).filterMap fun | .loc q => some (q, copyIdx N x) | _ => none).toFinset

private theorem mem_copyVars_iff (N : ZoneNode Q) (tgt : TargetChoice N) (y : ZoneVar Q) :
    y ∈ copyVars N tgt ↔
      ∃ x : {x // x ∈ N.zone.vars}, Atom.loc y.1 ∈ tgt.act x ∧ y.2 = copyIdx N x := by
  classical
  unfold copyVars
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨x, a, ha, hEq⟩
    cases a <;> simp only [Option.some.injEq, reduceCtorEq] at hEq
    rcases y with ⟨yq, yi⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact ⟨x, ha, rfl⟩
  · rintro ⟨x, hx, hy⟩
    refine ⟨x, .loc y.1, hx, ?_⟩
    simp only [Option.some.injEq]
    exact Prod.ext rfl hy.symm

/-- New active variables `Var(Z')` created in Step 3 (`main.tex:689-696`). -/
noncomputable def zoneSuccVars (N : ZoneNode Q) (tgt : TargetChoice N) : Finset (ZoneVar Q) := by
  classical
  exact ((resetLocs N tgt).image fun q ↦ (q, 1)) ∪ copyVars N tgt

theorem mem_zoneSuccVars_iff (N : ZoneNode Q) (tgt : TargetChoice N) (y : ZoneVar Q) :
    y ∈ zoneSuccVars N tgt ↔
      (y.2 = 1 ∧ ((∃ x, Atom.resetLoc y.1 ∈ tgt.act x) ∨
        (∃ q₀, Atom.resetLoc y.1 ∈ tgt.inact q₀))) ∨
      (∃ x, Atom.loc y.1 ∈ tgt.act x ∧ y.2 = copyIdx N x) := by
  classical
  unfold zoneSuccVars
  rw [Finset.mem_union, Finset.mem_image, mem_copyVars_iff]
  constructor
  · rintro (⟨q, hq, hEq⟩ | hcopy)
    · rcases y with ⟨yq, yi⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, (mem_resetLocs_iff N tgt q).1 hq⟩
    · exact Or.inr hcopy
  · rintro (⟨hy1, hres⟩ | hcopy)
    · left
      refine ⟨y.1, (mem_resetLocs_iff N tgt y.1).2 hres, Prod.ext rfl hy1.symm⟩
    · exact Or.inr hcopy

/-- New inactive location set `IA'` created in Step 3 (`main.tex:693-696`). -/
noncomputable def zoneSuccInactive (N : ZoneNode Q) (tgt : TargetChoice N) : Finset Q := by
  classical
  let fromAct : Finset Q := N.zone.vars.attach.biUnion fun x ↦
    ((tgt.act x).filterMap fun | .deactivateLoc q => some q | _ => none).toFinset
  let fromInact : Finset Q := N.inactive.attach.biUnion fun q₀ ↦
    ((tgt.inact q₀).filterMap fun
      | .loc q => some q
      | .deactivateLoc q => some q
      | _ => none).toFinset
  exact fromAct ∪ fromInact

theorem mem_zoneSuccInactive_iff (N : ZoneNode Q) (tgt : TargetChoice N) (q : Q) :
    q ∈ zoneSuccInactive N tgt ↔
      (∃ x, Atom.deactivateLoc q ∈ tgt.act x) ∨
      (∃ q₀, Atom.loc q ∈ tgt.inact q₀ ∨ Atom.deactivateLoc q ∈ tgt.inact q₀) := by
  classical
  unfold zoneSuccInactive
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach, true_and,
    List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro (⟨x, a, ha, hEq⟩ | ⟨q₀, a, ha, hEq⟩)
    · cases a <;> simp only [Option.some.injEq, reduceCtorEq] at hEq
      subst hEq; exact Or.inl ⟨x, ha⟩
    · cases a <;> simp only [Option.some.injEq, reduceCtorEq] at hEq
      · subst hEq; exact Or.inr ⟨q₀, Or.inl ha⟩
      · subst hEq; exact Or.inr ⟨q₀, Or.inr ha⟩
  · rintro (⟨x, hx⟩ | ⟨q₀, hq₀ | hq₀⟩)
    · exact Or.inl ⟨x, .deactivateLoc q, hx, rfl⟩
    · exact Or.inr ⟨q₀, .loc q, hq₀, rfl⟩
    · exact Or.inr ⟨q₀, .deactivateLoc q, hq₀, rfl⟩

/-- Combined distance graph `Z₃ = Z₂ ∧ Φ` over old and new active variables (`main.tex:698`). -/
private noncomputable def zoneSuccG3 (N : ZoneNode Q) (tgt : TargetChoice N) :
    DistGraph ({x // x ∈ N.zone.vars} ⊕ {y // y ∈ zoneSuccVars N tgt}) where
  weight u w := match u, w with
    | none, none => (zoneSuccG2 N tgt).weight none none
    | none, some (.inl x) => (zoneSuccG2 N tgt).weight none (some x)
    | some (.inl x), none => (zoneSuccG2 N tgt).weight (some x) none
    | some (.inl x₁), some (.inl x₂) => (zoneSuccG2 N tgt).weight (some x₁) (some x₂)
    | none, some (.inr y) => if y.1.2 = 1 then 0 else .infty
    | some (.inr _), none => 0
    | some (.inl x), some (.inr y) => if y.1.2 = copyIdx N x then 0 else .infty
    | some (.inr y), some (.inl x) => if y.1.2 = copyIdx N x then 0 else .infty
    | some (.inr _), some (.inr _) => .infty

private theorem zoneSuccG3_sat_iff (N : ZoneNode Q) (tgt : TargetChoice N)
    (v : {x // x ∈ N.zone.vars} → ℝ) (v' : {y // y ∈ zoneSuccVars N tgt} → ℝ) :
    (zoneSuccG3 N tgt).Sat (Sum.elim v v') ↔
      (zoneSuccG2 N tgt).Sat v ∧
      (∀ y, 0 ≤ v' y) ∧
      (∀ y, y.1.2 = 1 → v' y = 0) ∧
      (∀ x y, y.1.2 = copyIdx N x → v' y = v x) := by
  rw [DistGraph.sat_iff, DistGraph.sat_iff]
  constructor
  · intro h
    refine ⟨fun u w ↦ ?_, fun y ↦ ?_, fun y hy ↦ ?_, fun x y hxy ↦ ?_⟩
    · cases u with
      | none =>
        cases w with
        | none =>
          simpa only [zoneSuccG3, DistGraph.evalVal_none] using h none none
        | some x =>
          simpa only [zoneSuccG3, DistGraph.evalVal_none, DistGraph.evalVal_some,
            Sum.elim_inl] using h none (some (.inl x))
      | some x₁ =>
        cases w with
        | none =>
          simpa only [zoneSuccG3, DistGraph.evalVal_none, DistGraph.evalVal_some,
            Sum.elim_inl] using h (some (.inl x₁)) none
        | some x₂ =>
          simpa only [zoneSuccG3, DistGraph.evalVal_some, Sum.elim_inl]
            using h (some (.inl x₁)) (some (.inl x₂))
    · have hy := h (some (.inr y)) none
      simp only [zoneSuccG3, DistGraph.evalVal_some, DistGraph.evalVal_none, Sum.elim_inr,
        Bound.sat_zero_iff] at hy
      linarith
    · have h1 := h none (some (.inr y))
      have h2 := h (some (.inr y)) none
      simp only [zoneSuccG3, hy, ↓reduceIte, DistGraph.evalVal_none, DistGraph.evalVal_some,
        Sum.elim_inr, Bound.sat_zero_iff] at h1 h2
      linarith
    · have h1 := h (some (.inl x)) (some (.inr y))
      have h2 := h (some (.inr y)) (some (.inl x))
      simp only [zoneSuccG3, hxy, ↓reduceIte, DistGraph.evalVal_some, Sum.elim_inl, Sum.elim_inr,
        Bound.sat_zero_iff] at h1 h2
      linarith
  · rintro ⟨hv, hnn, hres, hcopy⟩ u w
    cases u with
    | none =>
      cases w with
      | none =>
        simpa only [zoneSuccG3, DistGraph.evalVal_none] using hv none none
      | some z =>
        cases z with
        | inl x =>
          simpa only [zoneSuccG3, DistGraph.evalVal_none, DistGraph.evalVal_some,
            Sum.elim_inl] using hv none (some x)
        | inr y =>
          simp only [zoneSuccG3, DistGraph.evalVal_none, DistGraph.evalVal_some, Sum.elim_inr]
          split_ifs with hy
          · rw [hres y hy]; simp
          · exact Bound.sat_infty _
    | some z₁ =>
      cases z₁ with
      | inl x₁ =>
        cases w with
        | none =>
          simpa only [zoneSuccG3, DistGraph.evalVal_none, DistGraph.evalVal_some,
            Sum.elim_inl] using hv (some x₁) none
        | some z₂ =>
          cases z₂ with
          | inl x₂ =>
            simpa only [zoneSuccG3, DistGraph.evalVal_some, Sum.elim_inl]
              using hv (some x₁) (some x₂)
          | inr y =>
            simp only [zoneSuccG3, DistGraph.evalVal_some, Sum.elim_inl, Sum.elim_inr]
            split_ifs with hxy
            · rw [hcopy x₁ y hxy]; simp
            · exact Bound.sat_infty _
      | inr y₁ =>
        cases w with
        | none =>
          simp only [zoneSuccG3, DistGraph.evalVal_none, DistGraph.evalVal_some, Sum.elim_inr,
            Bound.sat_zero_iff]
          linarith [hnn y₁]
        | some z₂ =>
          cases z₂ with
          | inl x₂ =>
            simp only [zoneSuccG3, DistGraph.evalVal_some, Sum.elim_inl, Sum.elim_inr]
            split_ifs with hxy
            · rw [hcopy x₂ y₁ hxy]; simp
            · exact Bound.sat_infty _
          | inr _ => exact Bound.sat_infty _

/-- The 4-step successor zone node `(Z', IA')` computed from `(Z, IA)` and target tuple `tgt`
(`main.tex:649-706`). -/
noncomputable def zoneSucc (N : ZoneNode Q) (tgt : TargetChoice N) : ZoneNode Q := by
  classical
  exact
    { zone :=
        { vars := zoneSuccVars N tgt
          graph := (zoneSuccG3 N tgt).canonicalize.restrict Sum.inr }
      inactive := zoneSuccInactive N tgt }

@[simp]
theorem zoneSucc_vars (N : ZoneNode Q) (tgt : TargetChoice N) :
    (zoneSucc N tgt).zone.vars = zoneSuccVars N tgt := by
  classical
  rfl

@[simp]
theorem zoneSucc_inactive (N : ZoneNode Q) (tgt : TargetChoice N) :
    (zoneSucc N tgt).inactive = zoneSuccInactive N tgt := by
  classical
  rfl

private theorem zoneSuccG3_no_neg_cycle {N : ZoneNode Q} (hne : N.zone.IsNonempty)
    (tgt : TargetChoice N) (hno2 : ¬ (zoneSuccG2 N tgt).HasNegCycle) :
    ¬ (zoneSuccG3 N tgt).HasNegCycle := by
  classical
  rw [DistGraph.hasNegCycle_iff_semantics_empty] at hno2 ⊢
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.2 hno2
  have hvSat : (zoneSuccG2 N tgt).Sat v := (DistGraph.mem_semantics_iff _ _).1 hv
  have hvnn : ∀ x, 0 ≤ v x := by
    obtain ⟨⟨v₀, d, hd0, hv₀, hEq⟩, _⟩ := (zoneSuccG2_sat_iff hne tgt v).1 hvSat
    have hv₀nn := ((Zone.satVal_iff _ _).1 hv₀).1
    intro x; linarith [hv₀nn x, hEq x]
  let v' : {y // y ∈ zoneSuccVars N tgt} → ℝ := fun y ↦
    if h : ∃ x, y.1.2 = copyIdx N x then v h.choose else 0
  have hsat3 : (zoneSuccG3 N tgt).Sat (Sum.elim v v') := by
    rw [zoneSuccG3_sat_iff]
    refine ⟨hvSat, fun y ↦ ?_, fun y hy ↦ ?_, fun x y hxy ↦ ?_⟩
    · dsimp only [v']
      split_ifs with h
      · exact hvnn h.choose
      · exact le_rfl
    · dsimp only [v']
      have hnot : ¬ ∃ x, y.1.2 = copyIdx N x := by
        rintro ⟨x, hx⟩
        exact copyIdx_ne_one N x (hx.symm.trans hy)
      simp only [hnot, ↓reduceDIte]
    · dsimp only [v']
      have hex : ∃ x', y.1.2 = copyIdx N x' := ⟨x, hxy⟩
      simp only [hex, ↓reduceDIte]
      have hEq : hex.choose = x := copyIdx_injective N (hex.choose_spec.symm.trans hxy)
      rw [hEq]
  exact Set.nonempty_iff_ne_empty.1
    ⟨Sum.elim v v', (DistGraph.mem_semantics_iff _ _).2 hsat3⟩

/-- Exact valuation semantics of `zoneSucc N tgt`: a non-negative valuation `v'` satisfies
`(zoneSucc N tgt).zone` iff it is the reset/copy image of some `v` satisfying `zoneSuccG2 N tgt`. -/
theorem zoneSucc_satVal_iff {N : ZoneNode Q} (hne : N.zone.IsNonempty)
    (tgt : TargetChoice N) (hno2 : ¬ (zoneSuccG2 N tgt).HasNegCycle)
    (v' : {y // y ∈ (zoneSucc N tgt).zone.vars} → ℝ) :
    (zoneSucc N tgt).zone.SatVal v' ↔
      ∃ v : {x // x ∈ N.zone.vars} → ℝ,
        (zoneSuccG2 N tgt).Sat v ∧
        (∀ y, y.1.2 = 1 → v' y = 0) ∧
        (∀ x y, y.1.2 = copyIdx N x → v' y = v x) := by
  classical
  have hno3 := zoneSuccG3_no_neg_cycle hne tgt hno2
  rw [Zone.satVal_iff]
  unfold zoneSucc
  dsimp only
  let v'' : {y // y ∈ zoneSuccVars N tgt} → ℝ := fun y ↦ v' y
  let f : {y // y ∈ zoneSuccVars N tgt} ↪
      ({x // x ∈ N.zone.vars} ⊕ {y // y ∈ zoneSuccVars N tgt}) := ⟨Sum.inr, Sum.inr_injective⟩
  have hproj := DistGraph.restrict_canonicalize_semantics (zoneSuccG3 N tgt) hno3 f v''
  change ((∀ y, 0 ≤ v'' y) ∧ ((zoneSuccG3 N tgt).canonicalize.restrict f).Sat v'') ↔ _
  rw [hproj]
  constructor
  · rintro ⟨_, w, hw, hwf⟩
    have hwEq : w = Sum.elim (fun x ↦ w (.inl x)) v'' := by
      funext z
      cases z with
      | inl x => rfl
      | inr y => exact hwf y
    rw [hwEq, zoneSuccG3_sat_iff] at hw
    exact ⟨fun x ↦ w (.inl x), hw.1, hw.2.2.1, hw.2.2.2⟩
  · rintro ⟨v, hv2, hres, hcopy⟩
    have hvnn : ∀ x, 0 ≤ v x := by
      obtain ⟨⟨v₀, d, hd0, hv₀, hEq⟩, _⟩ := (zoneSuccG2_sat_iff hne tgt v).1 hv2
      have hv₀nn := ((Zone.satVal_iff _ _).1 hv₀).1
      intro x; linarith [hv₀nn x, hEq x]
    have hv'nn : ∀ y : {y // y ∈ zoneSuccVars N tgt}, 0 ≤ v'' y := by
      intro y
      dsimp only [v'']
      rcases (mem_zoneSuccVars_iff N tgt y.1).1 y.2 with ⟨hy1, _⟩ | ⟨x, _, hxy⟩
      · rw [hres y hy1]
      · rw [hcopy x y hxy]; exact hvnn x
    refine ⟨hv'nn, Sum.elim v v'', ?_, fun _ ↦ rfl⟩
    rw [zoneSuccG3_sat_iff]
    exact ⟨hv2, hv'nn, hres, hcopy⟩

theorem zoneSucc_isNonempty {N : ZoneNode Q} (hne : N.zone.IsNonempty)
    (tgt : TargetChoice N) (hno2 : ¬ (zoneSuccG2 N tgt).HasNegCycle) :
    (zoneSucc N tgt).zone.IsNonempty := by
  classical
  have hno2' := hno2
  rw [DistGraph.hasNegCycle_iff_semantics_empty] at hno2'
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.2 hno2'
  have hvSat : (zoneSuccG2 N tgt).Sat v := (DistGraph.mem_semantics_iff _ _).1 hv
  let v' : {y // y ∈ (zoneSucc N tgt).zone.vars} → ℝ := fun y ↦
    if h : ∃ x, y.1.2 = copyIdx N x then v h.choose else 0
  refine ⟨v', (zoneSucc_satVal_iff hne tgt hno2 v').2 ⟨v, hvSat, ?_, ?_⟩⟩
  · intro y hy
    have hnot : ¬ ∃ x, y.1.2 = copyIdx N x := by
      rintro ⟨x, hx⟩; exact copyIdx_ne_one N x (hx.symm.trans hy)
    simp only [v', hnot, ↓reduceDIte]
  · intro x y hxy
    have hex : ∃ x', y.1.2 = copyIdx N x' := ⟨x, hxy⟩
    simp only [v', hex, ↓reduceDIte]
    rw [copyIdx_injective N (hex.choose_spec.symm.trans hxy)]

/-! ### Lemma B.1 (`lem:succ-zone`): Completeness and Sharp Soundness -/

/-- **Lemma B.1 (`lem:succ-zone`, completeness direction)**: If `γ ∈ ⟦(Z, IA)⟧` and `γ →_{d,a} γ'`
in `A`, then there exists a valid target choice `tgt` whose `Z₂` is consistent and such that
`γ' ∈ ⟦zoneSucc (Z, IA) tgt⟧`. -/
theorem succZone_complete {A : OneATA Q α} {N : ZoneNode Q} {γ γ' : Config Q} {d : NNReal} {a : α}
    (hγ : γ ∈ N.semantics) (hstep : A.Step d a γ γ') :
    ∃ tgt : TargetChoice N,
      tgt.IsValid A N a ∧
      ¬ (zoneSuccG2 N tgt).HasNegCycle ∧
      γ' ∈ (zoneSucc N tgt).semantics := by
  classical
  rcases hγ with ⟨hAct, hsat0, hmemγ⟩
  have hne : N.zone.IsNonempty := ⟨fun x ↦ (hAct x : ℝ), hsat0⟩
  rw [OneATA.step_iff, OneATA.discreteStep_iff] at hstep
  rcases hstep with ⟨ch, hchMem, hchSat, hγ'⟩
  let tgt : TargetChoice N :=
    { act := fun x ↦ ch (x.1.1, .active (hAct x + d))
      inact := fun q ↦ ch (q.1, .inactive) }
  have hshiftAct : ∀ x : {x // x ∈ N.zone.vars},
      (x.1.1, ClockVal.active (hAct x + d)) ∈ Config.shift d γ := by
    intro x
    rw [Config.mem_shift_iff]
    exact ⟨.active (hAct x), (hmemγ _).2 (Or.inl ⟨x, rfl⟩), by simp⟩
  have hshiftInact : ∀ q : {q // q ∈ N.inactive},
      (q.1, ClockVal.inactive) ∈ Config.shift d γ := by
    intro q
    rw [Config.mem_shift_iff]
    exact ⟨.inactive, (hmemγ _).2 (Or.inr ⟨q.1, q.2, rfl⟩), by simp⟩
  have hvalid : tgt.IsValid A N a := by
    refine ⟨fun x ↦ hchMem _ (hshiftAct x), fun q ↦ hchMem _ (hshiftInact q), ?_, ?_⟩
    · intro x hff
      have hs := (Conjunct.satisfiableAt_iff _ _).1 (hchSat _ (hshiftAct x)) .ff hff
      exact hs
    · intro q hff
      have hs := (Conjunct.satisfiableAt_iff _ _).1 (hchSat _ (hshiftInact q)) .ff hff
      exact hs
  let v : {x // x ∈ N.zone.vars} → ℝ := fun x ↦ (hAct x : ℝ) + (d : ℝ)
  have hv2 : (zoneSuccG2 N tgt).Sat v := by
    rw [zoneSuccG2_sat_iff hne tgt v]
    refine ⟨⟨fun x ↦ (hAct x : ℝ), (d : ℝ), d.coe_nonneg, hsat0, fun _ ↦ rfl⟩, fun x I hI ↦ ?_⟩
    have hs := (Conjunct.satisfiableAt_iff _ _).1 (hchSat _ (hshiftAct x)) (.guard I) hI
    simpa [v, NNReal.coe_add] using hs
  have hno2 : ¬ (zoneSuccG2 N tgt).HasNegCycle := by
    rw [DistGraph.hasNegCycle_iff_semantics_empty]
    exact Set.nonempty_iff_ne_empty.1 ⟨v, (DistGraph.mem_semantics_iff _ _).2 hv2⟩
  refine ⟨tgt, hvalid, hno2, ?_⟩
  let hAct' : {y // y ∈ (zoneSucc N tgt).zone.vars} → NNReal := fun y ↦
    if h : ∃ x, y.1.2 = copyIdx N x then hAct h.choose + d else 0
  have hsat' : (zoneSucc N tgt).zone.SatVal (fun y ↦ (hAct' y : ℝ)) := by
    rw [zoneSucc_satVal_iff hne tgt hno2]
    refine ⟨v, hv2, fun y hy ↦ ?_, fun x y hxy ↦ ?_⟩
    · have hnot : ¬ ∃ x, y.1.2 = copyIdx N x := by
        rintro ⟨x, hx⟩; exact copyIdx_ne_one N x (hx.symm.trans hy)
      simp only [hAct', hnot, ↓reduceDIte, NNReal.coe_zero]
    · have hex : ∃ x', y.1.2 = copyIdx N x' := ⟨x, hxy⟩
      simp only [hAct', hex, ↓reduceDIte, NNReal.coe_add, v]
      rw [copyIdx_injective N (hex.choose_spec.symm.trans hxy)]
  refine ⟨hAct', hsat', fun r ↦ ?_⟩
  rw [hγ']
  constructor
  · rintro ⟨s, hs, hrs⟩
    rw [Config.mem_shift_iff] at hs
    rcases hs with ⟨v₀, hv₀, hval⟩
    rw [Conjunct.mem_minModel_iff] at hrs
    rcases (hmemγ (s.1, v₀)).1 hv₀ with ⟨x, hxEq⟩ | ⟨q₀, hq₀, hqEq⟩
    · rcases Prod.mk.inj hxEq with ⟨hs1, hv0Eq⟩
      have hsEq : s = (x.1.1, ClockVal.active (hAct x + d)) := by
        refine Prod.ext hs1 ?_
        rw [hval, hv0Eq, ClockVal.addDelay_active]
      rw [hsEq] at hrs
      rcases hrs with ⟨hloc, hr2⟩ | ⟨hres, hr2⟩ | ⟨hdeact, hr2⟩
      · left
        have hyMem : (r.1, copyIdx N x) ∈ zoneSuccVars N tgt :=
          (mem_zoneSuccVars_iff N tgt _).2 (Or.inr ⟨x, hloc, rfl⟩)
        refine ⟨⟨(r.1, copyIdx N x), hyMem⟩, ?_⟩
        have hex : ∃ x', copyIdx N x = copyIdx N x' := ⟨x, rfl⟩
        have hchx : hex.choose = x := copyIdx_injective N hex.choose_spec.symm
        refine Prod.ext rfl ?_
        dsimp only [hAct']
        simp only [hex, ↓reduceDIte, hchx]
        exact hr2
      · left
        have hyMem : (r.1, 1) ∈ zoneSuccVars N tgt :=
          (mem_zoneSuccVars_iff N tgt _).2 (Or.inl ⟨rfl, Or.inl ⟨x, hres⟩⟩)
        refine ⟨⟨(r.1, 1), hyMem⟩, ?_⟩
        have hnot : ¬ ∃ x', (1 : ℕ) = copyIdx N x' := by
          rintro ⟨x', hx'⟩; exact copyIdx_ne_one N x' hx'.symm
        refine Prod.ext rfl ?_
        dsimp only [hAct']
        simp only [hnot, ↓reduceDIte]
        exact hr2
      · right
        have hqMem : r.1 ∈ zoneSuccInactive N tgt :=
          (mem_zoneSuccInactive_iff N tgt r.1).2 (Or.inl ⟨x, hdeact⟩)
        exact ⟨r.1, hqMem, Prod.ext rfl hr2⟩
    · rcases Prod.mk.inj hqEq with ⟨hs1, hv0Eq⟩
      have hsEq : s = (q₀, ClockVal.inactive) := by
        refine Prod.ext hs1 ?_
        rw [hval, hv0Eq, ClockVal.addDelay_inactive]
      rw [hsEq] at hrs
      rcases hrs with ⟨hloc, hr2⟩ | ⟨hres, hr2⟩ | ⟨hdeact, hr2⟩
      · right
        have hqMem : r.1 ∈ zoneSuccInactive N tgt :=
          (mem_zoneSuccInactive_iff N tgt r.1).2 (Or.inr ⟨⟨q₀, hq₀⟩, Or.inl hloc⟩)
        exact ⟨r.1, hqMem, Prod.ext rfl hr2⟩
      · left
        have hyMem : (r.1, 1) ∈ zoneSuccVars N tgt :=
          (mem_zoneSuccVars_iff N tgt _).2 (Or.inl ⟨rfl, Or.inr ⟨⟨q₀, hq₀⟩, hres⟩⟩)
        refine ⟨⟨(r.1, 1), hyMem⟩, ?_⟩
        have hnot : ¬ ∃ x', (1 : ℕ) = copyIdx N x' := by
          rintro ⟨x', hx'⟩; exact copyIdx_ne_one N x' hx'.symm
        refine Prod.ext rfl ?_
        dsimp only [hAct']
        simp only [hnot, ↓reduceDIte]
        exact hr2
      · right
        have hqMem : r.1 ∈ zoneSuccInactive N tgt :=
          (mem_zoneSuccInactive_iff N tgt r.1).2 (Or.inr ⟨⟨q₀, hq₀⟩, Or.inr hdeact⟩)
        exact ⟨r.1, hqMem, Prod.ext rfl hr2⟩
  · rintro (⟨y, rfl⟩ | ⟨q, hq, rfl⟩)
    · rcases (mem_zoneSuccVars_iff N tgt y.1).1 y.2 with ⟨hy1, ⟨x, hres⟩ | ⟨q₀, hres⟩⟩ |
          ⟨x, hloc, hxy⟩
      · have hnot : ¬ ∃ x', y.1.2 = copyIdx N x' := by
          rintro ⟨x', hx'⟩; exact copyIdx_ne_one N x' (hx'.symm.trans hy1)
        refine ⟨(x.1.1, .active (hAct x + d)), hshiftAct x, ?_⟩
        rw [Conjunct.mem_minModel_iff]
        right; left
        refine ⟨hres, ?_⟩
        simp only [hAct', hnot, ↓reduceDIte]
      · have hnot : ¬ ∃ x', y.1.2 = copyIdx N x' := by
          rintro ⟨x', hx'⟩; exact copyIdx_ne_one N x' (hx'.symm.trans hy1)
        refine ⟨(q₀.1, .inactive), hshiftInact q₀, ?_⟩
        rw [Conjunct.mem_minModel_iff]
        right; left
        refine ⟨hres, ?_⟩
        simp only [hAct', hnot, ↓reduceDIte]
      · have hex : ∃ x', y.1.2 = copyIdx N x' := ⟨x, hxy⟩
        have hchx : hex.choose = x := copyIdx_injective N (hex.choose_spec.symm.trans hxy)
        refine ⟨(x.1.1, .active (hAct x + d)), hshiftAct x, ?_⟩
        rw [Conjunct.mem_minModel_iff]
        left
        refine ⟨hloc, ?_⟩
        simp only [hAct', hex, ↓reduceDIte, hchx]
    · rcases (mem_zoneSuccInactive_iff N tgt q).1 hq with ⟨x, hdeact⟩ | ⟨q₀, hloc | hdeact⟩
      · refine ⟨(x.1.1, .active (hAct x + d)), hshiftAct x, ?_⟩
        rw [Conjunct.mem_minModel_iff]
        exact Or.inr (Or.inr ⟨hdeact, rfl⟩)
      · refine ⟨(q₀.1, .inactive), hshiftInact q₀, ?_⟩
        rw [Conjunct.mem_minModel_iff]
        exact Or.inl ⟨hloc, rfl⟩
      · refine ⟨(q₀.1, .inactive), hshiftInact q₀, ?_⟩
        rw [Conjunct.mem_minModel_iff]
        exact Or.inr (Or.inr ⟨hdeact, rfl⟩)

/-- **Lemma B.1 (`lem:succ-zone`, sharp soundness repair)**: For any valid target choice `tgt` with
consistent `Z₂` and any `γ' ∈ ⟦zoneSucc (Z, IA) tgt⟧`, there exist `γ ∈ ⟦(Z, IA)⟧`, `d : NNReal`,
and a concrete successor `γ'₀ ⊆ γ'` such that `γ →_{d, a} γ'₀`. -/
theorem succZone_sound_subset {A : OneATA Q α} {N : ZoneNode Q} {a : α}
    (hne : N.zone.IsNonempty) (tgt : TargetChoice N) (hvalid : tgt.IsValid A N a)
    (hno2 : ¬ (zoneSuccG2 N tgt).HasNegCycle) {γ' : Config Q}
    (hγ' : γ' ∈ (zoneSucc N tgt).semantics) :
    ∃ (γ : Config Q) (d : NNReal) (γ'₀ : Config Q),
      γ ∈ N.semantics ∧ γ'₀ ⊆ γ' ∧ A.Step d a γ γ'₀ := by
  classical
  rcases hγ' with ⟨hAct', hsat', hmemγ'⟩
  obtain ⟨v, hv2, hres', hcopy'⟩ := (zoneSucc_satVal_iff hne tgt hno2 _).1 hsat'
  obtain ⟨⟨v₀, dR, hd0, hv₀, hvEq⟩, hguards⟩ := (zoneSuccG2_sat_iff hne tgt v).1 hv2
  have hv₀nn : ∀ x, 0 ≤ v₀ x := ((Zone.satVal_iff N.zone v₀).1 hv₀).1
  let hAct : {x // x ∈ N.zone.vars} → NNReal := fun x ↦ ⟨v₀ x, hv₀nn x⟩
  let d : NNReal := ⟨dR, hd0⟩
  let γ : Config Q := N.configOf hAct
  have hγMem : γ ∈ N.semantics := ZoneNode.configOf_mem_semantics hv₀
  have hact_shift : ∀ (s : State Q), s ∈ Config.shift d γ →
      (∃ x : {x // x ∈ N.zone.vars}, s = (x.1.1, .active (hAct x + d))) ∨
      (∃ q : {q // q ∈ N.inactive}, s = (q.1, .inactive)) := by
    intro s hs
    rw [Config.mem_shift_iff] at hs
    rcases hs with ⟨v1, hv1, hval⟩
    rcases (ZoneNode.mem_configOf_iff N hAct _).1 hv1 with ⟨x, hxEq⟩ | ⟨q, hq, hqEq⟩
    · rcases Prod.mk.inj hxEq with ⟨hs1, hv1Eq⟩
      left
      refine ⟨x, Prod.ext hs1 ?_⟩
      rw [hval, hv1Eq, ClockVal.addDelay_active]
    · rcases Prod.mk.inj hqEq with ⟨hs1, hv1Eq⟩
      right
      refine ⟨⟨q, hq⟩, Prod.ext hs1 ?_⟩
      rw [hval, hv1Eq, ClockVal.addDelay_inactive]
  let ch : State Q → Conjunct Q := fun s ↦
    if h1 : ∃ x : {x // x ∈ N.zone.vars}, s = (x.1.1, .active (hAct x + d)) then
      tgt.act h1.choose
    else if h2 : ∃ q : {q // q ∈ N.inactive}, s = (q.1, .inactive) then
      tgt.inact h2.choose
    else []
  let γ'₀ : Config Q := (Config.shift d γ).biUnion fun s ↦ Conjunct.minModel (ch s) s.2
  have hstep : A.Step d a γ γ'₀ := by
    rw [OneATA.step_iff, OneATA.discreteStep_iff]
    refine ⟨ch, ?_, ?_, fun r ↦ by simp only [γ'₀, Finset.mem_biUnion]⟩
    · intro s hs
      rcases hact_shift s hs with hex1 | hex2
      · simp only [ch, hex1, ↓reduceDIte]
        have hs1 : s.1 = hex1.choose.1.1 := congrArg Prod.fst hex1.choose_spec
        rw [hs1]
        exact hvalid.1 hex1.choose
      · have hnot1 : ¬ ∃ x : {x // x ∈ N.zone.vars}, s = (x.1.1, .active (hAct x + d)) := by
          rintro ⟨x, hx⟩
          have h2eq := (congrArg Prod.snd hx).symm.trans (congrArg Prod.snd hex2.choose_spec)
          cases h2eq
        simp only [ch, hnot1, ↓reduceDIte, hex2]
        have hs1 : s.1 = hex2.choose.1 := congrArg Prod.fst hex2.choose_spec
        rw [hs1]
        exact hvalid.2.1 hex2.choose
    · intro s hs
      rw [Conjunct.satisfiableAt_iff]
      rcases hact_shift s hs with hex1 | hex2
      · simp only [ch, hex1, ↓reduceDIte]
        intro at0 hat0
        cases at0 with
        | ff => exact hvalid.2.2.1 hex1.choose hat0
        | guard I =>
          dsimp only
          have hs2 : s.2 = .active (hAct hex1.choose + d) := congrArg Prod.snd hex1.choose_spec
          rw [hs2, ClockVal.satInterval_active]
          have hvx : ((hAct hex1.choose + d : NNReal) : ℝ) = v hex1.choose := by
            simp only [hAct, d]
            exact (hvEq hex1.choose).symm
          rw [hvx]
          exact hguards hex1.choose I hat0
        | _ => trivial
      · have hnot1 : ¬ ∃ x : {x // x ∈ N.zone.vars}, s = (x.1.1, .active (hAct x + d)) := by
          rintro ⟨x, hx⟩
          have h2eq := (congrArg Prod.snd hx).symm.trans (congrArg Prod.snd hex2.choose_spec)
          cases h2eq
        simp only [ch, hnot1, ↓reduceDIte, hex2]
        intro at0 hat0
        cases at0 with
        | ff => exact hvalid.2.2.2 hex2.choose hat0
        | guard I =>
          have hs2 : s.2 = .inactive := congrArg Prod.snd hex2.choose_spec
          rw [hs2]
          exact ClockVal.satInterval_inactive I
        | _ => trivial
  refine ⟨γ, d, γ'₀, hγMem, ?_, hstep⟩
  intro r hr
  simp only [γ'₀, Finset.mem_biUnion] at hr
  rcases hr with ⟨s, hs, hrs⟩
  rw [hmemγ']
  rcases hact_shift s hs with hex1 | hex2
  · simp only [ch, hex1, ↓reduceDIte] at hrs
    have hs2 : s.2 = .active (hAct hex1.choose + d) := congrArg Prod.snd hex1.choose_spec
    rw [hs2, Conjunct.mem_minModel_iff] at hrs
    rcases hrs with ⟨hloc, hr2⟩ | ⟨hres, hr2⟩ | ⟨hdeact, hr2⟩
    · left
      have hyMem : (r.1, copyIdx N hex1.choose) ∈ zoneSuccVars N tgt :=
        (mem_zoneSuccVars_iff N tgt _).2 (Or.inr ⟨hex1.choose, hloc, rfl⟩)
      refine ⟨⟨(r.1, copyIdx N hex1.choose), hyMem⟩, Prod.ext rfl ?_⟩
      rw [hr2]
      congr 1
      apply NNReal.eq
      have hc := hcopy' hex1.choose ⟨(r.1, copyIdx N hex1.choose), hyMem⟩ rfl
      rw [hc, hvEq hex1.choose]
      rfl
    · left
      have hyMem : (r.1, 1) ∈ zoneSuccVars N tgt :=
        (mem_zoneSuccVars_iff N tgt _).2 (Or.inl ⟨rfl, Or.inl ⟨hex1.choose, hres⟩⟩)
      refine ⟨⟨(r.1, 1), hyMem⟩, Prod.ext rfl ?_⟩
      rw [hr2]
      congr 1
      apply NNReal.eq
      exact (hres' ⟨(r.1, 1), hyMem⟩ rfl).symm
    · right
      exact ⟨r.1, (mem_zoneSuccInactive_iff N tgt r.1).2 (Or.inl ⟨hex1.choose, hdeact⟩),
        Prod.ext rfl hr2⟩
  · have hnot1 : ¬ ∃ x : {x // x ∈ N.zone.vars}, s = (x.1.1, .active (hAct x + d)) := by
      rintro ⟨x, hx⟩
      have h2eq := (congrArg Prod.snd hx).symm.trans (congrArg Prod.snd hex2.choose_spec)
      cases h2eq
    simp only [ch, hnot1, ↓reduceDIte, hex2] at hrs
    have hs2 : s.2 = .inactive := congrArg Prod.snd hex2.choose_spec
    rw [hs2, Conjunct.mem_minModel_iff] at hrs
    rcases hrs with ⟨hloc, hr2⟩ | ⟨hres, hr2⟩ | ⟨hdeact, hr2⟩
    · right
      exact ⟨r.1, (mem_zoneSuccInactive_iff N tgt r.1).2 (Or.inr ⟨hex2.choose, Or.inl hloc⟩),
        Prod.ext rfl hr2⟩
    · left
      have hyMem : (r.1, 1) ∈ zoneSuccVars N tgt :=
        (mem_zoneSuccVars_iff N tgt _).2 (Or.inl ⟨rfl, Or.inr ⟨hex2.choose, hres⟩⟩)
      refine ⟨⟨(r.1, 1), hyMem⟩, Prod.ext rfl ?_⟩
      rw [hr2]
      congr 1
      apply NNReal.eq
      exact (hres' ⟨(r.1, 1), hyMem⟩ rfl).symm
    · right
      exact ⟨r.1, (mem_zoneSuccInactive_iff N tgt r.1).2 (Or.inr ⟨hex2.choose, Or.inr hdeact⟩),
        Prod.ext rfl hr2⟩

/-- Exact equality holds in Lemma B.1 whenever the target choice `tgt` is collision-consistent on
the pre-step valuation (in particular, when distinct same-location variables in `Var(Z)` choose
equal disjuncts whenever their clock values coincide). -/
theorem succZone_exact_of_consistent {A : OneATA Q α} {N : ZoneNode Q} {a : α}
    (hne : N.zone.IsNonempty) (tgt : TargetChoice N) (hvalid : tgt.IsValid A N a)
    (hno2 : ¬ (zoneSuccG2 N tgt).HasNegCycle) {γ' : Config Q}
    (hγ' : γ' ∈ (zoneSucc N tgt).semantics)
    (hcons : ∀ x₁ x₂ : {x // x ∈ N.zone.vars}, x₁.1.1 = x₂.1.1 → tgt.act x₁ = tgt.act x₂) :
    ∃ (γ : Config Q) (d : NNReal), γ ∈ N.semantics ∧ A.Step d a γ γ' := by
  classical
  rcases hγ' with ⟨hAct', hsat', hmemγ'⟩
  obtain ⟨v, hv2, hres', hcopy'⟩ := (zoneSucc_satVal_iff hne tgt hno2 _).1 hsat'
  obtain ⟨⟨v₀, dR, hd0, hv₀, hvEq⟩, hguards⟩ := (zoneSuccG2_sat_iff hne tgt v).1 hv2
  have hv₀nn : ∀ x, 0 ≤ v₀ x := ((Zone.satVal_iff N.zone v₀).1 hv₀).1
  let hAct : {x // x ∈ N.zone.vars} → NNReal := fun x ↦ ⟨v₀ x, hv₀nn x⟩
  let d : NNReal := ⟨dR, hd0⟩
  let γ : Config Q := N.configOf hAct
  have hact_shift : ∀ (s : State Q), s ∈ Config.shift d γ →
      (∃ x : {x // x ∈ N.zone.vars}, s = (x.1.1, .active (hAct x + d))) ∨
      (∃ q : {q // q ∈ N.inactive}, s = (q.1, .inactive)) := by
    intro s hs
    rw [Config.mem_shift_iff] at hs
    rcases hs with ⟨v1, hv1, hval⟩
    rcases (ZoneNode.mem_configOf_iff N hAct _).1 hv1 with ⟨x, hxEq⟩ | ⟨q, hq, hqEq⟩
    · rcases Prod.mk.inj hxEq with ⟨hs1, hv1Eq⟩
      left; exact ⟨x, Prod.ext hs1 (by rw [hval, hv1Eq, ClockVal.addDelay_active])⟩
    · rcases Prod.mk.inj hqEq with ⟨hs1, hv1Eq⟩
      right; exact ⟨⟨q, hq⟩, Prod.ext hs1 (by rw [hval, hv1Eq, ClockVal.addDelay_inactive])⟩
  let ch : State Q → Conjunct Q := fun s ↦
    if h1 : ∃ x : {x // x ∈ N.zone.vars}, s = (x.1.1, .active (hAct x + d)) then
      tgt.act h1.choose
    else if h2 : ∃ q : {q // q ∈ N.inactive}, s = (q.1, .inactive) then
      tgt.inact h2.choose
    else []
  have hch_act : ∀ x : {x // x ∈ N.zone.vars},
      ch (x.1.1, .active (hAct x + d)) = tgt.act x := by
    intro x
    have hex : ∃ x' : {x // x ∈ N.zone.vars},
        (x.1.1, ClockVal.active (hAct x + d)) = (x'.1.1, .active (hAct x' + d)) := ⟨x, rfl⟩
    simp only [ch, hex, ↓reduceDIte]
    exact hcons hex.choose x (congrArg Prod.fst hex.choose_spec).symm
  have hch_inact : ∀ q : {q // q ∈ N.inactive}, ch (q.1, .inactive) = tgt.inact q := by
    intro q
    have hnot : ¬ ∃ x : {x // x ∈ N.zone.vars},
        (q.1, ClockVal.inactive) = (x.1.1, .active (hAct x + d)) := by
      rintro ⟨x, hx⟩; cases congrArg Prod.snd hx
    have hex : ∃ q' : {q // q ∈ N.inactive},
        (q.1, ClockVal.inactive) = (q'.1, .inactive) := ⟨q, rfl⟩
    simp only [ch, hnot, ↓reduceDIte, hex]
    have hqEq : hex.choose = q := Subtype.ext (congrArg Prod.fst hex.choose_spec).symm
    rw [hqEq]
  refine ⟨γ, d, ZoneNode.configOf_mem_semantics hv₀, ?_⟩
  rw [OneATA.step_iff, OneATA.discreteStep_iff]
  refine ⟨ch, ?_, ?_, fun r ↦ ?_⟩
  · intro s hs
    rcases hact_shift s hs with ⟨x, rfl⟩ | ⟨q, rfl⟩
    · rw [hch_act x]; exact hvalid.1 x
    · rw [hch_inact q]; exact hvalid.2.1 q
  · intro s hs
    rw [Conjunct.satisfiableAt_iff]
    rcases hact_shift s hs with ⟨x, rfl⟩ | ⟨q, rfl⟩
    · rw [hch_act x]
      intro at0 hat0
      cases at0 with
      | ff => exact hvalid.2.2.1 x hat0
      | guard I =>
        dsimp only
        rw [ClockVal.satInterval_active]
        have hvx : ((hAct x + d : NNReal) : ℝ) = v x := by
          simp only [hAct, d]; exact (hvEq x).symm
        rw [hvx]; exact hguards x I hat0
      | _ => trivial
    · rw [hch_inact q]
      intro at0 hat0
      cases at0 with
      | ff => exact hvalid.2.2.2 q hat0
      | guard I => exact ClockVal.satInterval_inactive I
      | _ => trivial
  · rw [hmemγ']
    constructor
    · rintro (⟨y, rfl⟩ | ⟨q, hq, rfl⟩)
      · rcases (mem_zoneSuccVars_iff N tgt y.1).1 y.2 with ⟨hy1, ⟨x, hres⟩ | ⟨q₀, hres⟩⟩ |
            ⟨x, hloc, hxy⟩
        · refine ⟨(x.1.1, .active (hAct x + d)),
            (Config.mem_shift_iff _ _ _).2 ⟨.active (hAct x),
              (ZoneNode.mem_configOf_iff N hAct _).2 (Or.inl ⟨x, rfl⟩), by simp⟩, ?_⟩
          rw [hch_act x, Conjunct.mem_minModel_iff]
          refine Or.inr (Or.inl ⟨hres, ?_⟩)
          dsimp only; congr 1; exact NNReal.eq (by simpa using hres' y hy1)
        · refine ⟨(q₀.1, .inactive),
            (Config.mem_shift_iff _ _ _).2 ⟨.inactive,
              (ZoneNode.mem_configOf_iff N hAct _).2 (Or.inr ⟨q₀.1, q₀.2, rfl⟩), by simp⟩, ?_⟩
          rw [hch_inact q₀, Conjunct.mem_minModel_iff]
          refine Or.inr (Or.inl ⟨hres, ?_⟩)
          dsimp only; congr 1; exact NNReal.eq (by simpa using hres' y hy1)
        · refine ⟨(x.1.1, .active (hAct x + d)),
            (Config.mem_shift_iff _ _ _).2 ⟨.active (hAct x),
              (ZoneNode.mem_configOf_iff N hAct _).2 (Or.inl ⟨x, rfl⟩), by simp⟩, ?_⟩
          rw [hch_act x, Conjunct.mem_minModel_iff]
          refine Or.inl ⟨hloc, ?_⟩
          dsimp only; congr 1; apply NNReal.eq
          rw [NNReal.coe_add]
          exact (hcopy' x y hxy).trans (hvEq x)
      · rcases (mem_zoneSuccInactive_iff N tgt q).1 hq with ⟨x, hdeact⟩ | ⟨q₀, hloc | hdeact⟩
        · refine ⟨(x.1.1, .active (hAct x + d)),
            (Config.mem_shift_iff _ _ _).2 ⟨.active (hAct x),
              (ZoneNode.mem_configOf_iff N hAct _).2 (Or.inl ⟨x, rfl⟩), by simp⟩, ?_⟩
          rw [hch_act x, Conjunct.mem_minModel_iff]
          exact Or.inr (Or.inr ⟨hdeact, rfl⟩)
        · refine ⟨(q₀.1, .inactive),
            (Config.mem_shift_iff _ _ _).2 ⟨.inactive,
              (ZoneNode.mem_configOf_iff N hAct _).2 (Or.inr ⟨q₀.1, q₀.2, rfl⟩), by simp⟩, ?_⟩
          rw [hch_inact q₀, Conjunct.mem_minModel_iff]
          exact Or.inl ⟨hloc, rfl⟩
        · refine ⟨(q₀.1, .inactive),
            (Config.mem_shift_iff _ _ _).2 ⟨.inactive,
              (ZoneNode.mem_configOf_iff N hAct _).2 (Or.inr ⟨q₀.1, q₀.2, rfl⟩), by simp⟩, ?_⟩
          rw [hch_inact q₀, Conjunct.mem_minModel_iff]
          exact Or.inr (Or.inr ⟨hdeact, rfl⟩)
    · rintro ⟨s, hs, hrs⟩
      rcases hact_shift s hs with ⟨x, rfl⟩ | ⟨q₀, rfl⟩
      · rw [hch_act x, Conjunct.mem_minModel_iff] at hrs
        rcases hrs with ⟨hloc, hr2⟩ | ⟨hres, hr2⟩ | ⟨hdeact, hr2⟩
        · left
          have hyMem : (r.1, copyIdx N x) ∈ zoneSuccVars N tgt :=
            (mem_zoneSuccVars_iff N tgt _).2 (Or.inr ⟨x, hloc, rfl⟩)
          refine ⟨⟨(r.1, copyIdx N x), hyMem⟩, Prod.ext rfl ?_⟩
          rw [hr2]; dsimp only; congr 1; apply NNReal.eq
          rw [NNReal.coe_add]
          exact ((hcopy' x ⟨(r.1, copyIdx N x), hyMem⟩ rfl).trans (hvEq x)).symm
        · left
          have hyMem : (r.1, 1) ∈ zoneSuccVars N tgt :=
            (mem_zoneSuccVars_iff N tgt _).2 (Or.inl ⟨rfl, Or.inl ⟨x, hres⟩⟩)
          refine ⟨⟨(r.1, 1), hyMem⟩, Prod.ext rfl ?_⟩
          rw [hr2]; dsimp only; congr 1
          exact NNReal.eq (by simpa using (hres' ⟨(r.1, 1), hyMem⟩ rfl).symm)
        · right
          exact ⟨r.1, (mem_zoneSuccInactive_iff N tgt r.1).2 (Or.inl ⟨x, hdeact⟩),
            Prod.ext rfl hr2⟩
      · rw [hch_inact q₀, Conjunct.mem_minModel_iff] at hrs
        rcases hrs with ⟨hloc, hr2⟩ | ⟨hres, hr2⟩ | ⟨hdeact, hr2⟩
        · right
          exact ⟨r.1, (mem_zoneSuccInactive_iff N tgt r.1).2 (Or.inr ⟨q₀, Or.inl hloc⟩),
            Prod.ext rfl hr2⟩
        · left
          have hyMem : (r.1, 1) ∈ zoneSuccVars N tgt :=
            (mem_zoneSuccVars_iff N tgt _).2 (Or.inl ⟨rfl, Or.inr ⟨q₀, hres⟩⟩)
          refine ⟨⟨(r.1, 1), hyMem⟩, Prod.ext rfl ?_⟩
          rw [hr2]; dsimp only; congr 1
          exact NNReal.eq (by simpa using (hres' ⟨(r.1, 1), hyMem⟩ rfl).symm)
        · right
          exact ⟨r.1, (mem_zoneSuccInactive_iff N tgt r.1).2 (Or.inr ⟨q₀, Or.inr hdeact⟩),
            Prod.ext rfl hr2⟩

/-! ### Zone Graph Transitions, Reachability, and Theorem B.2 (`thm:zonecas`) -/

/-- One symbolic transition `(Z, IA) →_a (Z', IA')` in the zone graph of `A`
(`main.tex:708-716`). -/
def ZoneGraph.Step (A : OneATA Q α) (N : ZoneNode Q) (a : α) (N' : ZoneNode Q) : Prop :=
  N.zone.IsNonempty ∧
  ∃ tgt : TargetChoice N,
    tgt.IsValid A N a ∧ ¬ (zoneSuccG2 N tgt).HasNegCycle ∧ N' = zoneSucc N tgt

/-- Characterization of `ZoneGraph.Step`. -/
theorem ZoneGraph.step_iff (A : OneATA Q α) (N : ZoneNode Q) (a : α) (N' : ZoneNode Q) :
    ZoneGraph.Step A N a N' ↔
      N.zone.IsNonempty ∧
      ∃ tgt : TargetChoice N,
        tgt.IsValid A N a ∧ ¬ (zoneSuccG2 N tgt).HasNegCycle ∧ N' = zoneSucc N tgt := by rfl

/-- Reachability `N₁ →* N₂` in the zone graph of `A`. -/
inductive ZoneGraph.Reachable (A : OneATA Q α) : ZoneNode Q → ZoneNode Q → Prop
  /-- Zero-step reachability. -/
  | refl (N : ZoneNode Q) : ZoneGraph.Reachable A N N
  /-- Prepend one symbolic step. -/
  | step {N₁ N₂ N₃ : ZoneNode Q} {a : α} :
      ZoneGraph.Step A N₁ a N₂ → ZoneGraph.Reachable A N₂ N₃ → ZoneGraph.Reachable A N₁ N₃

theorem ZoneGraph.reachable_trans {A : OneATA Q α} {N₁ N₂ N₃ : ZoneNode Q}
    (h1 : ZoneGraph.Reachable A N₁ N₂) (h2 : ZoneGraph.Reachable A N₂ N₃) :
    ZoneGraph.Reachable A N₁ N₃ := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem ZoneGraph.complete_aux {A : OneATA Q α} {w : TimedWord α}
    {N : ZoneNode Q} {γ γ' : Config Q} (hγ : γ ∈ N.semantics) (hrun : A.Run w γ γ') :
    ∃ N', ZoneGraph.Reachable A N N' ∧ γ' ∈ N'.semantics := by
  induction w generalizing N γ with
  | nil =>
    rw [OneATA.run_nil_iff] at hrun
    subst hrun
    exact ⟨N, .refl N, hγ⟩
  | cons da rest ih =>
    rcases da with ⟨d, a⟩
    rw [OneATA.run_cons_iff] at hrun
    rcases hrun with ⟨γ₁, hstep, hrest⟩
    obtain ⟨tgt, hvalid, hno2, hγ₁⟩ := succZone_complete hγ hstep
    have hne : N.zone.IsNonempty := (ZoneNode.semantics_nonempty_iff N).1 ⟨γ, hγ⟩
    have hzstep : ZoneGraph.Step A N a (zoneSucc N tgt) := ⟨hne, tgt, hvalid, hno2, rfl⟩
    obtain ⟨N', hreach, hγ'⟩ := ih hγ₁ hrest
    exact ⟨N', .step hzstep hreach, hγ'⟩

theorem ZoneGraph.sound_aux {A : OneATA Q α} {N₁ N₂ : ZoneNode Q}
    (hreach : ZoneGraph.Reachable A N₁ N₂) {γ₂ : Config Q} (hγ₂ : γ₂ ∈ N₂.semantics) :
    ∃ (w : TimedWord α) (γ₁ γ₂' : Config Q),
      γ₁ ∈ N₁.semantics ∧ γ₂' ⊆ γ₂ ∧ A.Run w γ₁ γ₂' := by
  induction hreach with
  | refl N =>
    exact ⟨[], γ₂, γ₂, hγ₂, Finset.Subset.rfl, (OneATA.run_nil_iff _ _ _).2 rfl⟩
  | step hs _ ih =>
    rcases hs with ⟨hne, tgt, hvalid, hno2, rfl⟩
    obtain ⟨w, γm, γ₂', hγm, hsub2, hrunm⟩ := ih hγ₂
    obtain ⟨γ₁, d, γm₀, hγ₁, hsubm, hstep1⟩ := succZone_sound_subset hne tgt hvalid hno2 hγm
    obtain ⟨γ₂'', hrunm₀, hsub2'⟩ := OneATA.run_mono hsubm hrunm
    exact ⟨(d, _) :: w, γ₁, γ₂'', hγ₁, hsub2'.trans hsub2,
      (OneATA.run_cons_iff _ _ _ _ _ _).2 ⟨γm₀, hstep1, hrunm₀⟩⟩

theorem ZoneGraph.reachable_nonempty {A : OneATA Q α} {N₁ N₂ : ZoneNode Q}
    (hne₁ : N₁.zone.IsNonempty) (hreach : ZoneGraph.Reachable A N₁ N₂) :
    N₂.zone.IsNonempty := by
  induction hreach with
  | refl _ => exact hne₁
  | step hs _ ih =>
    rcases hs with ⟨hne, tgt, _, hno2, rfl⟩
    exact ih (zoneSucc_isNonempty hne tgt hno2)

/-- **Theorem B.2 (`thm:zonecas`, `main.tex:1459-1461`)**: The zone graph of any 1-ATA `A` is
sound and complete for emptiness: `L(A) ≠ ∅` if and only if some accepting zone node is reachable
from the initial node `(Z₀, ∅)`. -/
theorem zoneGraph_sound_and_complete (A : OneATA Q α) :
    A.Lang.Nonempty ↔
      ∃ N, ZoneGraph.Reachable A (ZoneNode.init A.init) N ∧ N.IsAccepting A := by
  constructor
  · rintro ⟨w, hw⟩
    rw [OneATA.mem_lang_iff, OneATA.acceptsFrom_iff] at hw
    rcases hw with ⟨γf, hrun, hacc⟩
    have h0 : Config.init A.init ∈ (ZoneNode.init A.init).semantics :=
      (ZoneNode.mem_init_semantics_iff A.init _).2 rfl
    obtain ⟨N, hreach, hγf⟩ := ZoneGraph.complete_aux h0 hrun
    exact ⟨N, hreach, (ZoneNode.isAccepting_iff_of_mem hγf).2 hacc⟩
  · rintro ⟨N, hreach, haccN⟩
    have hneN : N.zone.IsNonempty :=
      ZoneGraph.reachable_nonempty (ZoneNode.init_isNonempty A.init) hreach
    obtain ⟨γ₂, hγ₂⟩ := (ZoneNode.semantics_nonempty_iff N).2 hneN
    obtain ⟨w, γ₁, γ₂', hγ₁, hsub2, hrun⟩ := ZoneGraph.sound_aux hreach hγ₂
    have hγ₁Eq : γ₁ = Config.init A.init := (ZoneNode.mem_init_semantics_iff A.init γ₁).1 hγ₁
    subst hγ₁Eq
    have hacc₂ : Config.IsAccepting A.accepting γ₂ := (ZoneNode.isAccepting_iff_of_mem hγ₂).1 haccN
    have hacc₂' : Config.IsAccepting A.accepting γ₂' := Config.isAccepting_mono hsub2 hacc₂
    exact ⟨w, (OneATA.mem_lang_iff A w).2 ((OneATA.acceptsFrom_iff A _ w).2 ⟨γ₂', hrun, hacc₂'⟩)⟩

end ZoneSucc

end Papers.arxiv_2501_17576
