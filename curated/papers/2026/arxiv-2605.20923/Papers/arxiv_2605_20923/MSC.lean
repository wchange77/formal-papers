module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Bollig, "Causal Past Logic for
   Runtime Verification of Distributed LLM Agent Workflows", arXiv:2605.20923,
   https://arxiv.org/abs/2605.20923. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
public import Mathlib.Order.Cover
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order

/-!
# Message Sequence Charts and Causal Order

This module formalizes Section 3 (`sec:executions`, `main.tex:401-492`) of
Benedikt Bollig, *Causal Past Logic for Runtime Verification of Distributed LLM Agent
Workflows* (`arXiv:2605.20923`), defining Message Sequence Charts (MSCs), their local and
causal orders, navigation operations (`lastLocal`, `lastVisible`, `nthEvent`), causal-past
decomposition for non-receive and receive events, and linear extensions of the causal order.

## Main definitions

* `Papers.arxiv_2605_20923.EventKind` — classification of events into local actions,
  receives, choices, and sends annotated with their intended receiving lifeline.
* `Papers.arxiv_2605_20923.MSC` — Definition 1 (`main.tex:425-474`), Message Sequence Chart.
* `Papers.arxiv_2605_20923.MSC.localLe`, `MSC.localLt`, `MSC.causalLe`, `MSC.causalLt` —
  local lifeline order and global causal order.
* `Papers.arxiv_2605_20923.MSC.lastLocal`, `MSC.lastVisible`, `MSC.localIndex`,
  `MSC.nthEvent` — previous-local event, latest causally visible event, 1-based local event
  index, and 1-based lifeline event lookup.
* `Papers.arxiv_2605_20923.MSC.IsCausalPrefix`, `MSC.IsLinearExtension` — causally closed
  prefixes and linear extensions of the causal partial order.

## Main results

* `Papers.arxiv_2605_20923.MSC.causalPartialOrder` — acyclicity makes `≤_M` a partial order
  (`main.tex:483`).
* `Papers.arxiv_2605_20923.MSC.lastVisible_eq_nthEvent` — latest visible event equals the
  `k`-th event on lifeline `B`, where `k = |{f ∈ E_B | f ≤_M e}|` (`main.tex:784-785`).
* `Papers.arxiv_2605_20923.MSC.exists_linearExtension` — every finite MSC admits a linear
  extension of its causal order.
-/

public section

namespace Papers.arxiv_2605_20923

universe u v w z

/-- Event classification in a Message Sequence Chart (`main.tex:434-439`): a local action
(`act`), a message receive (`recv`), a branching decision (`choice`), or a message send
(`send receiver`) annotated with its intended receiving lifeline. -/
inductive EventKind (L : Type u) where
  /-- A local action event. -/
  | act
  /-- A message receive event. -/
  | recv
  /-- A branching decision (choice) event. -/
  | choice
  /-- A message send event addressed to lifeline `receiver`. -/
  | send (receiver : L)
  deriving @[expose] DecidableEq, Repr

/-- **Definition 1 (Message Sequence Chart, `main.tex:425-474`)**.
A Message Sequence Chart over lifelines `L`, finite event set `E`, variables `Var`, and
value domain `Val` consists of local successor edges `localSucc`, message edges `msg`,
event kinds `kind`, lifeline assignment `pid`, and event valuations `val` satisfying
conditions (i)–(iv). -/
@[ext]
structure MSC (L : Type u) (E : Type v) (Var : Type w) (Val : Type z) where
  /-- Finiteness of the set of events `E`. -/
  finite_events : Finite E
  /-- Local immediate-successor relation `→ ⊆ E × E`. -/
  localSucc : E → E → Prop
  /-- Message relation `◁ ⊆ E × E` matching sends to receives. -/
  msg : E → E → Prop
  /-- Event classification `kind : E → {act, recv, choice} ⊎ ({send} × L)`. -/
  kind : E → EventKind L
  /-- Lifeline assignment `pid : E → L`. -/
  pid : E → L
  /-- Event valuation `val : E → Var → Val` recording the local store after each event. -/
  val : E → Var → Val
  /-- Condition (i): local successor edges stay on the same lifeline. -/
  localSucc_pid : ∀ ⦃e f : E⦄, localSucc e f → pid e = pid f
  /-- Condition (ii): on each lifeline `A`, `localSucc` is the immediate-successor (`CovBy`)
  relation of a linear order on `E_A = {e ∈ E | pid e = A}`. -/
  localSucc_isCovBy : ∀ A : L, ∃ (_ : LinearOrder {e : E // pid e = A}),
    ∀ x y : {e : E // pid e = A}, localSucc x.1 y.1 ↔ x ⋖ y
  /-- Condition (iii)(a): if `s ◁ r`, then `kind s = send (pid r)`. -/
  msg_kind_send : ∀ ⦃s r : E⦄, msg s r → kind s = .send (pid r)
  /-- Condition (iii)(b): if `s ◁ r`, then `kind r = recv`. -/
  msg_kind_recv : ∀ ⦃s r : E⦄, msg s r → kind r = .recv
  /-- Condition (iii)(c): if `s ◁ r`, then `pid s ≠ pid r`. -/
  msg_pid_ne : ∀ ⦃s r : E⦄, msg s r → pid s ≠ pid r
  /-- Condition (iii)(d): every receive event has a unique matching send event. -/
  recv_unique_send : ∀ ⦃r : E⦄, kind r = .recv → ∃! s : E, msg s r
  /-- Condition (iii)(e): every send event has at most one matching receive event. -/
  send_at_most_one_recv : ∀ ⦃s r₁ r₂ : E⦄, msg s r₁ → msg s r₂ → r₁ = r₂
  /-- Condition (iv): the directed graph generated by local successor edges and message edges
  is acyclic. -/
  acyclic : ∀ e : E, ¬ Relation.TransGen (fun x y ↦ localSucc x y ∨ msg x y) e e

namespace MSC

section BasicOrder

variable {L : Type u} {E : Type v} {Var : Type w} {Val : Type z}
variable (M : MSC L E Var Val)

/-- The reflexive transitive closure `≤_loc` of local successor edges (`main.tex:455-456`). -/
def localLe (e f : E) : Prop :=
  Relation.ReflTransGen M.localSucc e f

/-- The strict local order `<_loc` along a lifeline (`main.tex:456`). -/
def localLt (e f : E) : Prop :=
  M.localLe e f ∧ e ≠ f

/-- Characterization of the strict local order. -/
theorem localLt_iff {e f : E} : M.localLt e f ↔ M.localLe e f ∧ e ≠ f :=
  Iff.rfl

/-- One step of the causal graph: either a local successor edge or a message edge. -/
def causalEdge (e f : E) : Prop :=
  M.localSucc e f ∨ M.msg e f

/-- Characterization of a single causal edge. -/
theorem causalEdge_iff {e f : E} : M.causalEdge e f ↔ M.localSucc e f ∨ M.msg e f :=
  Iff.rfl

/-- The causal order `≤_M`, defined as the reflexive transitive closure of local successor
edges and message edges (`main.tex:481-482`). -/
def causalLe (e f : E) : Prop :=
  Relation.ReflTransGen M.causalEdge e f

/-- Induction principle along the causal order `M.causalLe`. -/
theorem causalLe_induction {e : E} {P : E → Prop} (hrefl : P e)
    (hstep : ∀ ⦃b c : E⦄, M.causalLe e b → (M.localSucc b c ∨ M.msg b c) → P b → P c)
    {f : E} (h : M.causalLe e f) : P f := by
  induction h with
  | refl => exact hrefl
  | tail hpre hedge ih => exact hstep hpre hedge ih

/-- The strict causal order `<_M`: `e ≤_M f` and `e ≠ f` (`main.tex:484`). -/
def causalLt (e f : E) : Prop :=
  M.causalLe e f ∧ e ≠ f

/-- Characterization of the strict causal order. -/
theorem causalLt_iff {e f : E} : M.causalLt e f ↔ M.causalLe e f ∧ e ≠ f :=
  Iff.rfl

/-- Local order preserves the lifeline identifier. -/
theorem localLe_pid {e f : E} (h : M.localLe e f) : M.pid e = M.pid f := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (M.localSucc_pid hstep)

/-- Reflexivity of the local order. -/
theorem localLe_refl (e : E) : M.localLe e e :=
  Relation.ReflTransGen.refl

/-- Transitivity of the local order. -/
theorem localLe_trans {e f g : E} (h₁ : M.localLe e f) (h₂ : M.localLe f g) : M.localLe e g :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A local successor edge implies the non-strict local order. -/
theorem localLe_of_localSucc {e f : E} (h : M.localSucc e f) : M.localLe e f :=
  Relation.ReflTransGen.single h

/-- Reflexivity of the causal order. -/
theorem causalLe_refl (e : E) : M.causalLe e e :=
  Relation.ReflTransGen.refl

/-- Transitivity of the causal order. -/
theorem causalLe_trans {e f g : E} (h₁ : M.causalLe e f) (h₂ : M.causalLe f g) : M.causalLe e g :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A local successor edge implies a causal edge. -/
theorem causalEdge_of_localSucc {e f : E} (h : M.localSucc e f) : M.causalEdge e f :=
  Or.inl h

/-- A message edge implies a causal edge. -/
theorem causalEdge_of_msg {s r : E} (h : M.msg s r) : M.causalEdge s r :=
  Or.inr h

/-- A local successor edge implies the causal order. -/
theorem causalLe_of_localSucc {e f : E} (h : M.localSucc e f) : M.causalLe e f :=
  Relation.ReflTransGen.single (Or.inl h)

/-- Local order implies causal order. -/
theorem causalLe_of_localLe {e f : E} (h : M.localLe e f) : M.causalLe e f := by
  induction h with
  | refl => exact M.causalLe_refl _
  | tail _ hstep ih => exact M.causalLe_trans ih (M.causalLe_of_localSucc hstep)

/-- A message edge implies the causal order. -/
theorem causalLe_of_msg {s r : E} (h : M.msg s r) : M.causalLe s r :=
  Relation.ReflTransGen.single (Or.inr h)

/-- A message edge implies the strict causal order (since `pid s ≠ pid r`). -/
theorem causalLt_of_msg {s r : E} (h : M.msg s r) : M.causalLt s r :=
  ⟨M.causalLe_of_msg h, fun heq ↦ M.msg_pid_ne h (congrArg M.pid heq)⟩

/-- Strict causal order is equivalent to nonempty causal reachability (`TransGen`). -/
theorem causalLt_iff_transGen {e f : E} :
    M.causalLt e f ↔ Relation.TransGen M.causalEdge e f := by
  constructor
  · rintro ⟨hle, hne⟩
    exact (Relation.reflTransGen_iff_eq_or_transGen.mp hle).resolve_left hne.symm
  · intro htr
    refine ⟨Relation.TransGen.to_reflTransGen htr, ?_⟩
    rintro rfl
    exact M.acyclic e htr

/-- Antisymmetry of the causal order, derived from acyclicity (`main.tex:483`). -/
theorem causalLe_antisymm {e f : E} (h₁ : M.causalLe e f) (h₂ : M.causalLe f e) : e = f := by
  by_contra hne
  have htr₁ : Relation.TransGen M.causalEdge e f := M.causalLt_iff_transGen.mp ⟨h₁, hne⟩
  have htr₂ : Relation.TransGen M.causalEdge f e :=
    M.causalLt_iff_transGen.mp ⟨h₂, fun h ↦ hne h.symm⟩
  exact M.acyclic e (Relation.TransGen.trans htr₁ htr₂)

/-- Strict causal order is irreflexive. -/
theorem causalLt_irrefl (e : E) : ¬ M.causalLt e e :=
  fun h ↦ h.2 rfl

/-- Strict causal order is asymmetric. -/
theorem causalLt_asymm {e f : E} (h : M.causalLt e f) : ¬ M.causalLt f e :=
  fun h' ↦ h.2 (M.causalLe_antisymm h.1 h'.1)

/-- Transitivity of strict causal order. -/
theorem causalLt_trans {e f g : E} (h₁ : M.causalLt e f) (h₂ : M.causalLt f g) : M.causalLt e g :=
  M.causalLt_iff_transGen.mpr
    (Relation.TransGen.trans (M.causalLt_iff_transGen.mp h₁) (M.causalLt_iff_transGen.mp h₂))

/-- Combining non-strict and strict causal order gives strict causal order. -/
theorem causalLt_of_le_of_lt {e f g : E} (h₁ : M.causalLe e f) (h₂ : M.causalLt f g) :
    M.causalLt e g :=
  ⟨M.causalLe_trans h₁ h₂.1, fun heq ↦ h₂.2 (M.causalLe_antisymm h₂.1 (heq ▸ h₁))⟩

/-- Combining strict and non-strict causal order gives strict causal order. -/
theorem causalLt_of_lt_of_le {e f g : E} (h₁ : M.causalLt e f) (h₂ : M.causalLe f g) :
    M.causalLt e g :=
  ⟨M.causalLe_trans h₁.1 h₂, fun heq ↦ h₁.2 (M.causalLe_antisymm h₁.1 (heq.symm ▸ h₂))⟩

/-- By acyclicity, the causal order `≤_M` forms a `PartialOrder` on `E` (`main.tex:483`). -/
@[instance_reducible]
def causalPartialOrder : PartialOrder E where
  le := M.causalLe
  lt := M.causalLt
  le_refl := M.causalLe_refl
  le_trans _ _ _ := M.causalLe_trans
  le_antisymm _ _ := M.causalLe_antisymm
  lt_iff_le_not_ge e f := by
    constructor
    · rintro ⟨hle, hne⟩
      exact ⟨hle, fun hge ↦ hne (M.causalLe_antisymm hle hge)⟩
    · rintro ⟨hle, hnge⟩
      exact ⟨hle, fun heq ↦ hnge (heq ▸ M.causalLe_refl e)⟩

/-- Antisymmetry of the local order. -/
theorem localLe_antisymm {e f : E} (h₁ : M.localLe e f) (h₂ : M.localLe f e) : e = f :=
  M.causalLe_antisymm (M.causalLe_of_localLe h₁) (M.causalLe_of_localLe h₂)

/-- A local successor edge implies the strict local order. -/
theorem localLt_of_localSucc {e f : E} (h : M.localSucc e f) : M.localLt e f :=
  ⟨M.localLe_of_localSucc h, fun heq ↦ M.acyclic e (Relation.TransGen.single (Or.inl (heq ▸ h)))⟩

/-- Strict local order implies strict causal order. -/
theorem causalLt_of_localLt {e f : E} (h : M.localLt e f) : M.causalLt e f :=
  ⟨M.causalLe_of_localLe h.1, h.2⟩

/-- Strict local order is irreflexive. -/
theorem localLt_irrefl (e : E) : ¬ M.localLt e e :=
  fun h ↦ h.2 rfl

/-- Strict local order is transitive. -/
theorem localLt_trans {e f g : E} (h₁ : M.localLt e f) (h₂ : M.localLt f g) : M.localLt e g :=
  ⟨M.localLe_trans h₁.1 h₂.1, fun heq ↦ h₁.2 (M.localLe_antisymm h₁.1 (heq ▸ h₂.1))⟩

/-- Combining non-strict and strict local order yields strict local order. -/
theorem localLt_of_le_of_lt {e f g : E} (h₁ : M.localLe e f) (h₂ : M.localLt f g) :
    M.localLt e g :=
  ⟨M.localLe_trans h₁ h₂.1, fun heq ↦ h₂.2 (M.localLe_antisymm h₂.1 (heq ▸ h₁))⟩

/-- Combining strict and non-strict local order yields strict local order. -/
theorem localLt_of_lt_of_le {e f g : E} (h₁ : M.localLt e f) (h₂ : M.localLe f g) :
    M.localLt e g :=
  ⟨M.localLe_trans h₁.1 h₂, fun heq ↦ h₁.2 (M.localLe_antisymm h₁.1 (heq.symm ▸ h₂))⟩

/-- On a finite linear order, the reflexive transitive closure of `CovBy` coincides with `≤`. -/
private theorem reflTransGen_covBy_iff_le {α : Type*} [Finite α] [LinearOrder α] (x y : α) :
    Relation.ReflTransGen (fun a b : α ↦ a ⋖ b) x y ↔ x ≤ y := by
  classical
  have : Fintype α := Fintype.ofFinite α
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ hcov ih => exact ih.trans hcov.le
  · intro hxy
    -- Strong induction on the cardinality of the closed interval `[x, y]`.
    let interval (a b : α) : Finset α := Finset.univ.filter (fun z ↦ a ≤ z ∧ z ≤ b)
    have hmain : ∀ n (a b : α), (interval a b).card = n → a ≤ b →
        Relation.ReflTransGen (fun u v : α ↦ u ⋖ v) a b := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro a b hcard hab
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact Relation.ReflTransGen.refl
        · let above : Finset α := Finset.univ.filter (fun z ↦ a < z ∧ z ≤ b)
          have hb_mem : b ∈ above := by
            simp [above, hlt]
          have hne : above.Nonempty := ⟨b, hb_mem⟩
          let m := above.min' hne
          have hm_mem : m ∈ above := Finset.min'_mem above hne
          have hm_gt : a < m := (Finset.mem_filter.mp hm_mem).2.1
          have hm_le : m ≤ b := (Finset.mem_filter.mp hm_mem).2.2
          have hcov : a ⋖ m := by
            refine ⟨hm_gt, fun z haz hzm ↦ ?_⟩
            have hz_mem : z ∈ above := Finset.mem_filter.mpr
              ⟨Finset.mem_univ z, haz, hzm.le.trans hm_le⟩
            exact not_lt_of_ge (Finset.min'_le above z hz_mem) hzm
          have hss : interval m b ⊂ interval a b := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro z hz
              rcases Finset.mem_filter.mp hz with ⟨_, hmz, hzb⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hm_gt.le.trans hmz, hzb⟩
            · intro heq
              have ha_mem : a ∈ interval a b := Finset.mem_filter.mpr
                ⟨Finset.mem_univ a, le_rfl, hab⟩
              rw [← heq] at ha_mem
              exact not_lt_of_ge (Finset.mem_filter.mp ha_mem).2.1 hm_gt
          have hcard_lt : (interval m b).card < n := hcard ▸ Finset.card_lt_card hss
          exact Relation.ReflTransGen.head hcov (ih _ hcard_lt m b rfl hm_le)
    exact hmain (interval x y).card x y rfl hxy

/-- Any linear order on `E_A` witnessing `localSucc_isCovBy` coincides with `M.localLe`. -/
private theorem localLe_iff_witness_le {A : L} (lo : LinearOrder {e : E // M.pid e = A})
    (hcov : ∀ x y : {e : E // M.pid e = A}, M.localSucc x.1 y.1 ↔ @CovBy _ lo.toLT x y)
    (x y : {e : E // M.pid e = A}) :
    M.localLe x.1 y.1 ↔ @LE.le _ lo.toLE x y := by
  have : Finite E := M.finite_events
  let _ : LinearOrder {e : E // M.pid e = A} := lo
  rw [← reflTransGen_covBy_iff_le x y]
  constructor
  · intro h
    have hgen : ∀ {e₁ e₂ : E}, M.localLe e₁ e₂ →
        ∀ (h₁ : M.pid e₁ = A) (h₂ : M.pid e₂ = A),
        Relation.ReflTransGen (fun a b : {e : E // M.pid e = A} ↦ a ⋖ b)
          ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ := by
      intro e₁ e₂ hle
      induction hle with
      | refl =>
        intro h₁ h₂
        exact Relation.ReflTransGen.refl
      | tail hpre hstep ih =>
        intro h₁ h₂
        have hm : M.pid _ = A := (M.localSucc_pid hstep).trans h₂
        exact Relation.ReflTransGen.tail (ih h₁ hm) ((hcov ⟨_, hm⟩ ⟨_, h₂⟩).mp hstep)
    exact hgen h x.2 y.2
  · intro h
    induction h with
    | refl => exact M.localLe_refl x.1
    | tail _ hstep ih => exact M.localLe_trans ih (M.localLe_of_localSucc ((hcov _ _).mpr hstep))

/-- Events on the same lifeline are linearly ordered by `M.localLe`. -/
theorem localLe_total {e f : E} (hpid : M.pid e = M.pid f) :
    M.localLe e f ∨ M.localLe f e := by
  obtain ⟨lo, hcov⟩ := M.localSucc_isCovBy (M.pid e)
  let _ : LinearOrder {g : E // M.pid g = M.pid e} := lo
  rcases le_total (⟨e, rfl⟩ : {g : E // M.pid g = M.pid e}) ⟨f, hpid.symm⟩ with h | h
  · exact Or.inl ((M.localLe_iff_witness_le lo hcov ⟨e, rfl⟩ ⟨f, hpid.symm⟩).mpr h)
  · exact Or.inr ((M.localLe_iff_witness_le lo hcov ⟨f, hpid.symm⟩ ⟨e, rfl⟩).mpr h)

/-- Trichotomy of the local order on a single lifeline. -/
theorem localLt_or_eq_or_localGt {e f : E} (hpid : M.pid e = M.pid f) :
    M.localLt e f ∨ e = f ∨ M.localLt f e := by
  by_cases heq : e = f
  · exact Or.inr (Or.inl heq)
  · rcases M.localLe_total hpid with h | h
    · exact Or.inl ⟨h, heq⟩
    · exact Or.inr (Or.inr ⟨h, fun h' ↦ heq h'.symm⟩)

/-- Characterization of `localSucc` as the covering relation of `localLt`. -/
theorem localSucc_iff_cov {e f : E} :
    M.localSucc e f ↔ M.localLt e f ∧ ∀ g : E, ¬ (M.localLt e g ∧ M.localLt g f) := by
  constructor
  · intro h
    have hpid : M.pid e = M.pid f := M.localSucc_pid h
    obtain ⟨lo, hcov⟩ := M.localSucc_isCovBy (M.pid e)
    let _ : LinearOrder {x : E // M.pid x = M.pid e} := lo
    have hce : (⟨e, rfl⟩ : {x : E // M.pid x = M.pid e}) ⋖ ⟨f, hpid.symm⟩ :=
      (hcov ⟨e, rfl⟩ ⟨f, hpid.symm⟩).mp h
    refine ⟨M.localLt_of_localSucc h, fun g ⟨heg, hgf⟩ ↦ ?_⟩
    have hgpid : M.pid g = M.pid e := (M.localLe_pid heg.1).symm
    have h1 : (⟨e, rfl⟩ : {x : E // M.pid x = M.pid e}) < ⟨g, hgpid⟩ := by
      rw [lt_iff_le_and_ne]
      exact ⟨(M.localLe_iff_witness_le lo hcov ⟨e, rfl⟩ ⟨g, hgpid⟩).mp heg.1,
        fun h' ↦ heg.2 (congrArg Subtype.val h')⟩
    have h2 : (⟨g, hgpid⟩ : {x : E // M.pid x = M.pid e}) < ⟨f, hpid.symm⟩ := by
      rw [lt_iff_le_and_ne]
      exact ⟨(M.localLe_iff_witness_le lo hcov ⟨g, hgpid⟩ ⟨f, hpid.symm⟩).mp hgf.1,
        fun h' ↦ hgf.2 (congrArg Subtype.val h')⟩
    exact hce.2 h1 h2
  · rintro ⟨hef, hno⟩
    have hpid : M.pid e = M.pid f := M.localLe_pid hef.1
    obtain ⟨lo, hcov⟩ := M.localSucc_isCovBy (M.pid e)
    let _ : LinearOrder {x : E // M.pid x = M.pid e} := lo
    rw [hcov ⟨e, rfl⟩ ⟨f, hpid.symm⟩]
    refine ⟨?_, fun g h1 h2 ↦ ?_⟩
    · rw [lt_iff_le_and_ne]
      exact ⟨(M.localLe_iff_witness_le lo hcov ⟨e, rfl⟩ ⟨f, hpid.symm⟩).mp hef.1,
        fun h' ↦ hef.2 (congrArg Subtype.val h')⟩
    · apply hno g.1
      refine ⟨⟨(M.localLe_iff_witness_le lo hcov ⟨e, rfl⟩ g).mpr h1.le, ?_⟩,
        ⟨(M.localLe_iff_witness_le lo hcov g ⟨f, hpid.symm⟩).mpr h2.le, ?_⟩⟩
      · intro heq
        exact h1.ne (Subtype.ext heq)
      · intro heq
        exact h2.ne (Subtype.ext heq)

/-- Every event has at most one immediate local predecessor. -/
theorem localSucc_unique_left {e₁ e₂ f : E} (h₁ : M.localSucc e₁ f) (h₂ : M.localSucc e₂ f) :
    e₁ = e₂ := by
  have hpid : M.pid e₁ = M.pid e₂ := (M.localSucc_pid h₁).trans (M.localSucc_pid h₂).symm
  rcases M.localLt_or_eq_or_localGt hpid with hlt | heq | hgt
  · exact ((M.localSucc_iff_cov.mp h₁).2 e₂ ⟨hlt, M.localLt_of_localSucc h₂⟩).elim
  · exact heq
  · exact ((M.localSucc_iff_cov.mp h₂).2 e₁ ⟨hgt, M.localLt_of_localSucc h₁⟩).elim

/-- Every event has at most one immediate local successor. -/
theorem localSucc_unique_right {e f₁ f₂ : E} (h₁ : M.localSucc e f₁) (h₂ : M.localSucc e f₂) :
    f₁ = f₂ := by
  have hpid : M.pid f₁ = M.pid f₂ := (M.localSucc_pid h₁).symm.trans (M.localSucc_pid h₂)
  rcases M.localLt_or_eq_or_localGt hpid with hlt | heq | hgt
  · exact ((M.localSucc_iff_cov.mp h₂).2 f₁ ⟨M.localLt_of_localSucc h₁, hlt⟩).elim
  · exact heq
  · exact ((M.localSucc_iff_cov.mp h₁).2 f₂ ⟨M.localLt_of_localSucc h₂, hgt⟩).elim

/-- On a single lifeline, causal order coincides with local order. -/
theorem causalLe_same_pid_iff_localLe {e f : E} (hpid : M.pid e = M.pid f) :
    M.causalLe e f ↔ M.localLe e f := by
  constructor
  · intro hc
    rcases M.localLe_total hpid with hle | hge
    · exact hle
    · have heq : e = f := M.causalLe_antisymm hc (M.causalLe_of_localLe hge)
      exact heq ▸ M.localLe_refl e
  · exact M.causalLe_of_localLe

/-- On a single lifeline, strict causal order coincides with strict local order. -/
theorem causalLt_same_pid_iff_localLt {e f : E} (hpid : M.pid e = M.pid f) :
    M.causalLt e f ↔ M.localLt e f := by
  constructor
  · rintro ⟨hc, hne⟩
    exact ⟨(M.causalLe_same_pid_iff_localLe hpid).mp hc, hne⟩
  · rintro ⟨hl, hne⟩
    exact ⟨M.causalLe_of_localLe hl, hne⟩

/-- Decomposing `M.localLt e f` at its final local successor step. -/
theorem localLt_iff_exists_localSucc_le {e f : E} :
    M.localLt e f ↔ ∃ g : E, M.localSucc g f ∧ M.localLe e g := by
  constructor
  · rintro ⟨hle, hne⟩
    rcases Relation.ReflTransGen.cases_tail hle with rfl | ⟨g, heg, hgf⟩
    · exact (hne rfl).elim
    · exact ⟨g, hgf, heg⟩
  · rintro ⟨g, hgf, heg⟩
    exact M.localLt_of_le_of_lt heg (M.localLt_of_localSucc hgf)

/-- Decomposing `M.causalLe f e` into either equality or a causal predecessor edge into `e`. -/
theorem causalLe_iff_eq_or_exists_pred {f e : E} :
    M.causalLe f e ↔ f = e ∨ ∃ g : E, M.causalLe f g ∧ M.causalEdge g e := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨g, hfg, hge⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨g, hfg, hge⟩
  · rintro (rfl | ⟨g, hfg, hge⟩)
    · exact M.causalLe_refl f
    · exact M.causalLe_trans hfg (Relation.ReflTransGen.single hge)

/-! ### Previous-local event `lastLocal` and latest visible event `lastVisible` -/

/-- The previous local event `last_loc(e) = max {f ∈ E_A | f <_A e}` (`main.tex:535-539`),
defined as the unique immediate local predecessor of `e` when one exists. -/
noncomputable def lastLocal (e : E) : Option E := by
  classical
  exact if h : ∃ f : E, M.localSucc f e then some h.choose else none

/-- `M.lastLocal e = some f` iff `f` is the immediate local predecessor of `e`. -/
theorem lastLocal_eq_some_iff_localSucc {e f : E} :
    M.lastLocal e = some f ↔ M.localSucc f e := by
  classical
  unfold lastLocal
  split_ifs with h
  · constructor
    · intro heq
      have hcf : h.choose = f := Option.some.inj heq
      exact hcf ▸ h.choose_spec
    · intro hf
      exact congrArg some (M.localSucc_unique_left h.choose_spec hf)
  · constructor
    · intro hnone
      cases hnone
    · intro hf
      exact (h ⟨f, hf⟩).elim

/-- `M.lastLocal e = some f` iff `f` is the maximum strictly earlier local event of `e`
(`main.tex:538`). -/
theorem lastLocal_eq_some_iff_max {e f : E} :
    M.lastLocal e = some f ↔ M.localLt f e ∧ ∀ g : E, M.localLt g e → M.localLe g f := by
  rw [M.lastLocal_eq_some_iff_localSucc, M.localSucc_iff_cov]
  constructor
  · rintro ⟨hfe, hno⟩
    refine ⟨hfe, fun g hge ↦ ?_⟩
    have hpid : M.pid g = M.pid f := (M.localLe_pid hge.1).trans (M.localLe_pid hfe.1).symm
    rcases M.localLt_or_eq_or_localGt hpid with hlt | rfl | hgt
    · exact hlt.1
    · exact M.localLe_refl g
    · exact (hno g ⟨hgt, hge⟩).elim
  · rintro ⟨hfe, hmax⟩
    refine ⟨hfe, fun g ⟨hfg, hge⟩ ↦ ?_⟩
    have hgf : M.localLe g f := hmax g hge
    exact hfg.2 (M.localLe_antisymm hfg.1 hgf)

/-- `M.lastLocal e = none` iff `e` has no strictly earlier local event on its lifeline. -/
theorem lastLocal_eq_none_iff {e : E} :
    M.lastLocal e = none ↔ ∀ f : E, ¬ M.localLt f e := by
  constructor
  · intro hnone f hlt
    obtain ⟨g, hge, _⟩ := M.localLt_iff_exists_localSucc_le.mp hlt
    have hsome : M.lastLocal e = some g := M.lastLocal_eq_some_iff_localSucc.mpr hge
    rw [hnone] at hsome
    cases hsome
  · intro hno
    cases h : M.lastLocal e with
    | none => rfl
    | some f =>
      exact (hno f (M.localLt_of_localSucc (M.lastLocal_eq_some_iff_localSucc.mp h))).elim

/-- Uniqueness of the maximum strictly earlier local event (`main.tex:545-546`). -/
theorem lastLocal_max_unique {e f₁ f₂ : E}
    (h₁ : M.localLt f₁ e ∧ ∀ g : E, M.localLt g e → M.localLe g f₁)
    (h₂ : M.localLt f₂ e ∧ ∀ g : E, M.localLt g e → M.localLe g f₂) :
    f₁ = f₂ :=
  M.localLe_antisymm (h₂.2 f₁ h₁.1) (h₁.2 f₂ h₂.1)

/-- The latest causally visible event of lifeline `B` from event `e`:
`last_B(e) = max {f ∈ E_B | f ≤_M e}` (`main.tex:540-544`). -/
noncomputable def lastVisible (B : L) (e : E) : Option E := by
  classical
  exact if h : ∃ f : E, M.pid f = B ∧ M.causalLe f e ∧
      ∀ g : E, M.pid g = B → M.causalLe g e → M.localLe g f then
    some h.choose
  else none

/-- Every nonempty set of events on a single lifeline has a local maximum. -/
private theorem exists_local_max {B : L} (P : E → Prop) (hne : ∃ f : E, M.pid f = B ∧ P f) :
    ∃ f : E, M.pid f = B ∧ P f ∧ ∀ g : E, M.pid g = B → P g → M.localLe g f := by
  classical
  have : Finite E := M.finite_events
  have : Fintype E := Fintype.ofFinite E
  obtain ⟨lo, hcov⟩ := M.localSucc_isCovBy B
  let _ : LinearOrder {e : E // M.pid e = B} := lo
  let S : Finset {e : E // M.pid e = B} := Finset.univ.filter (fun x ↦ P x.1)
  rcases hne with ⟨f₀, hf₀B, hf₀P⟩
  have hSne : S.Nonempty := ⟨⟨f₀, hf₀B⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀P⟩⟩
  let m := S.max' hSne
  have hm_mem : m ∈ S := Finset.max'_mem S hSne
  refine ⟨m.1, m.2, (Finset.mem_filter.mp hm_mem).2, fun g hgB hgP ↦ ?_⟩
  have hg_mem : (⟨g, hgB⟩ : {e : E // M.pid e = B}) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgP⟩
  exact (M.localLe_iff_witness_le lo hcov ⟨g, hgB⟩ m).mpr (Finset.le_max' S ⟨g, hgB⟩ hg_mem)

/-- Characterization of `M.lastVisible B e = some f` as the maximum `B`-event in the
causal past of `e` (`main.tex:543`). -/
theorem lastVisible_eq_some_iff {B : L} {e f : E} :
    M.lastVisible B e = some f ↔
      M.pid f = B ∧ M.causalLe f e ∧ ∀ g : E, M.pid g = B → M.causalLe g e → M.localLe g f := by
  classical
  unfold lastVisible
  split_ifs with h
  · constructor
    · intro heq
      have hcf : h.choose = f := Option.some.inj heq
      exact hcf ▸ h.choose_spec
    · rintro ⟨hfB, hfe, hfmax⟩
      obtain ⟨hcB, hce, hcmax⟩ := h.choose_spec
      have heq : h.choose = f := M.localLe_antisymm (hfmax h.choose hcB hce) (hcmax f hfB hfe)
      exact congrArg some heq
  · constructor
    · intro hnone
      cases hnone
    · intro hf
      exact (h ⟨f, hf⟩).elim

/-- `M.lastVisible B e = none` iff no event on lifeline `B` is causally visible from `e`. -/
theorem lastVisible_eq_none_iff {B : L} {e : E} :
    M.lastVisible B e = none ↔ ∀ f : E, M.pid f = B → ¬ M.causalLe f e := by
  constructor
  · intro hnone f hfB hfe
    obtain ⟨m, hmB, hme, hmmax⟩ := M.exists_local_max (fun x ↦ M.causalLe x e) ⟨f, hfB, hfe⟩
    have hsome : M.lastVisible B e = some m :=
      M.lastVisible_eq_some_iff.mpr ⟨hmB, hme, hmmax⟩
    rw [hnone] at hsome
    cases hsome
  · intro hno
    cases h : M.lastVisible B e with
    | none => rfl
    | some f =>
      obtain ⟨hfB, hfe, _⟩ := M.lastVisible_eq_some_iff.mp h
      exact (hno f hfB hfe).elim

/-- `M.lastVisible B e` is defined iff some `B`-event lies in the causal past of `e`. -/
theorem lastVisible_isSome_iff {B : L} {e : E} :
    (M.lastVisible B e).isSome ↔ ∃ f : E, M.pid f = B ∧ M.causalLe f e := by
  cases h : M.lastVisible B e with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    exact M.lastVisible_eq_none_iff.mp h
  | some f =>
    simp only [Option.isSome_some, true_iff]
    obtain ⟨hfB, hfe, _⟩ := M.lastVisible_eq_some_iff.mp h
    exact ⟨f, hfB, hfe⟩

/-- Uniqueness of the latest visible event on lifeline `B` (`main.tex:545-546`). -/
theorem lastVisible_max_unique {B : L} {e f₁ f₂ : E}
    (h₁ : M.pid f₁ = B ∧ M.causalLe f₁ e ∧ ∀ g : E, M.pid g = B → M.causalLe g e → M.localLe g f₁)
    (h₂ : M.pid f₂ = B ∧ M.causalLe f₂ e ∧ ∀ g : E, M.pid g = B → M.causalLe g e → M.localLe g f₂) :
    f₁ = f₂ :=
  M.localLe_antisymm (h₂.2.2 f₁ h₁.1 h₁.2.1) (h₁.2.2 f₂ h₂.1 h₂.2.1)

/-- Non-strictness on the owner lifeline: if `pid e = A`, then `last_A(e) = e`
(`main.tex:559-561`). -/
theorem lastVisible_self {A : L} {e : E} (he : M.pid e = A) :
    M.lastVisible A e = some e := by
  rw [M.lastVisible_eq_some_iff]
  refine ⟨he, M.causalLe_refl e, fun g hgA hge ↦ ?_⟩
  exact (M.causalLe_same_pid_iff_localLe (hgA.trans he.symm)).mp hge

/-! ### Matching send of a receive event -/

/-- The unique matching send event `s` with `s ◁ r` for a receive event `r`
(`main.tex:466`). -/
noncomputable def matchingSend (r : E) (hr : M.kind r = .recv) : E :=
  (M.recv_unique_send hr).choose

/-- `M.matchingSend r hr` is indeed connected to `r` by a message edge. -/
theorem msg_matchingSend {r : E} (hr : M.kind r = .recv) :
    M.msg (M.matchingSend r hr) r :=
  (M.recv_unique_send hr).choose_spec.1

/-- Any send event matched with `r` equals `M.matchingSend r hr`. -/
theorem matchingSend_unique {s r : E} (hr : M.kind r = .recv) (hmsg : M.msg s r) :
    s = M.matchingSend r hr :=
  (M.recv_unique_send hr).choose_spec.2 s hmsg

/-- The matching send of a receive event is strictly causally earlier than the receive. -/
theorem causalLt_matchingSend {r : E} (hr : M.kind r = .recv) :
    M.causalLt (M.matchingSend r hr) r :=
  M.causalLt_of_msg (M.msg_matchingSend hr)

/-- A non-receive event has no incoming message edge. -/
theorem not_msg_of_kind_ne_recv {s e : E} (hne : M.kind e ≠ .recv) : ¬ M.msg s e :=
  fun h ↦ hne (M.msg_kind_recv h)

end BasicOrder

section FiniteCounting

variable {L : Type u} {E : Type v} {Var : Type w} {Val : Type z}
variable [Fintype E] (M : MSC L E Var Val)

/-- The finite set `E_A = {e ∈ E | pid e = A}` of events on lifeline `A` (`main.tex:443`). -/
noncomputable def eventsOf (A : L) : Finset E := by
  classical
  exact Finset.univ.filter (fun e ↦ M.pid e = A)

/-- Membership characterization for `M.eventsOf A`. -/
@[simp]
theorem mem_eventsOf {A : L} {e : E} : e ∈ M.eventsOf A ↔ M.pid e = A := by
  classical
  simp [eventsOf]

/-- The finite set `{f ∈ E_B | f ≤_M e}` of `B`-events causally visible from `e`
(`main.tex:782`). -/
noncomputable def causalPastOn (B : L) (e : E) : Finset E := by
  classical
  exact Finset.univ.filter (fun f ↦ M.pid f = B ∧ M.causalLe f e)

/-- Membership characterization for `M.causalPastOn B e`. -/
theorem mem_causalPastOn {B : L} {e f : E} :
    f ∈ M.causalPastOn B e ↔ M.pid f = B ∧ M.causalLe f e := by
  classical
  simp [causalPastOn]

/-- `M.causalPastOn B e` is downward-closed along lifeline `B`. -/
theorem causalPastOn_downwardClosed {B : L} {e f g : E}
    (hf : f ∈ M.causalPastOn B e) (hgf : M.localLe g f) :
    g ∈ M.causalPastOn B e := by
  obtain ⟨hfB, hfe⟩ := M.mem_causalPastOn.mp hf
  exact M.mem_causalPastOn.mpr
    ⟨(M.localLe_pid hgf).trans hfB, M.causalLe_trans (M.causalLe_of_localLe hgf) hfe⟩

/-- Monotonicity of `causalPastOn` with respect to the causal order. -/
theorem causalPastOn_subset_of_causalLe {B : L} {e₁ e₂ : E} (h : M.causalLe e₁ e₂) :
    M.causalPastOn B e₁ ⊆ M.causalPastOn B e₂ := by
  intro f hf
  obtain ⟨hfB, hfe₁⟩ := M.mem_causalPastOn.mp hf
  exact M.mem_causalPastOn.mpr ⟨hfB, M.causalLe_trans hfe₁ h⟩

/-- The 1-based local index `idx(e) = |{f ∈ E_{pid e} | f ≤_M e}|` of event `e` on its
lifeline (`main.tex:656-657`). -/
noncomputable def localIndex (e : E) : ℕ :=
  (M.causalPastOn (M.pid e) e).card

/-- The cardinality of `M.causalPastOn (M.pid e) e` equals `M.localIndex e`. -/
theorem card_causalPastOn_self (e : E) :
    (M.causalPastOn (M.pid e) e).card = M.localIndex e := by
  unfold localIndex
  rfl

/-- Every event belongs to its own lifeline causal past. -/
theorem self_mem_causalPastOn (e : E) : e ∈ M.causalPastOn (M.pid e) e :=
  M.mem_causalPastOn.mpr ⟨rfl, M.causalLe_refl e⟩

/-- Every event has strictly positive 1-based local index. -/
theorem localIndex_pos (e : E) : 0 < M.localIndex e :=
  Finset.card_pos.mpr ⟨e, M.self_mem_causalPastOn e⟩

/-- Local index is strictly monotone along a lifeline. -/
theorem localIndex_lt_of_localLt {e₁ e₂ : E} (h : M.localLt e₁ e₂) :
    M.localIndex e₁ < M.localIndex e₂ := by
  have hpid : M.pid e₁ = M.pid e₂ := M.localLe_pid h.1
  unfold localIndex
  rw [hpid]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨M.causalPastOn_subset_of_causalLe (M.causalLe_of_localLe h.1), ?_⟩
  intro heq
  have he₂ : e₂ ∈ M.causalPastOn (M.pid e₂) e₁ := heq ▸ M.self_mem_causalPastOn e₂
  have hle : M.causalLe e₂ e₁ := (M.mem_causalPastOn.mp he₂).2
  exact h.2 (M.causalLe_antisymm (M.causalLe_of_localLe h.1) hle)

/-- Two events on the same lifeline with the same local index are equal. -/
theorem eq_of_pid_eq_of_localIndex_eq {e₁ e₂ : E}
    (hpid : M.pid e₁ = M.pid e₂) (hidx : M.localIndex e₁ = M.localIndex e₂) :
    e₁ = e₂ := by
  rcases M.localLt_or_eq_or_localGt hpid with hlt | heq | hgt
  · exact (ne_of_lt (M.localIndex_lt_of_localLt hlt) hidx).elim
  · exact heq
  · exact (ne_of_gt (M.localIndex_lt_of_localLt hgt) hidx).elim

/-- The `k`-th event `e^B_k` on lifeline `B` (1-based indexing, `main.tex:656-657`), returning
`some e` for the unique `e ∈ E_B` with `M.localIndex e = k`, and `none` if no such event
exists (in particular for `k = 0`). -/
noncomputable def nthEvent (B : L) (k : ℕ) : Option E := by
  classical
  exact if h : ∃ e : E, M.pid e = B ∧ M.localIndex e = k then some h.choose else none

/-- For `k = 0`, `M.nthEvent B 0 = none`. -/
@[simp]
theorem nthEvent_zero (B : L) : M.nthEvent B 0 = none := by
  classical
  unfold nthEvent
  split_ifs with h
  · rcases h with ⟨e, _, hidx⟩
    exact (Nat.ne_of_gt (M.localIndex_pos e) hidx).elim
  · rfl

/-- Characterization of `M.nthEvent B k = some e`. -/
theorem nthEvent_eq_some_iff {B : L} {k : ℕ} {e : E} :
    M.nthEvent B k = some e ↔ M.pid e = B ∧ M.localIndex e = k := by
  classical
  unfold nthEvent
  split_ifs with h
  · constructor
    · intro heq
      have hce : h.choose = e := Option.some.inj heq
      exact hce ▸ h.choose_spec
    · rintro ⟨heB, hidx⟩
      obtain ⟨hcB, hcidx⟩ := h.choose_spec
      exact congrArg some
        (M.eq_of_pid_eq_of_localIndex_eq (hcB.trans heB.symm) (hcidx.trans hidx.symm))
  · constructor
    · intro hnone
      cases hnone
    · intro he
      exact (h ⟨e, he⟩).elim

/-- Looking up an event by its own lifeline and local index recovers the event. -/
theorem nthEvent_localIndex (e : E) : M.nthEvent (M.pid e) (M.localIndex e) = some e :=
  M.nthEvent_eq_some_iff.mpr ⟨rfl, rfl⟩

/-- If `M.nthEvent B k = some e`, then `0 < k`. -/
theorem pos_of_nthEvent_eq_some {B : L} {k : ℕ} {e : E} (h : M.nthEvent B k = some e) :
    0 < k := by
  obtain ⟨_, rfl⟩ := M.nthEvent_eq_some_iff.mp h
  exact M.localIndex_pos e

/-- **Latest visible event as `k`-th event (`main.tex:784-785`)**:
For every lifeline `B` and event `e`, `last_B(e) = e^B_k` where `k = |{f ∈ E_B | f ≤_M e}|`
(with both sides `none` when `k = 0`). -/
theorem lastVisible_eq_nthEvent (B : L) (e : E) :
    M.lastVisible B e = M.nthEvent B (M.causalPastOn B e).card := by
  cases h : M.lastVisible B e with
  | none =>
    have hno := M.lastVisible_eq_none_iff.mp h
    have hempty : M.causalPastOn B e = ∅ := by
      ext f
      simp only [Finset.notMem_empty, iff_false]
      intro hf
      obtain ⟨hfB, hfe⟩ := M.mem_causalPastOn.mp hf
      exact hno f hfB hfe
    rw [hempty, Finset.card_empty, M.nthEvent_zero]
  | some f =>
    obtain ⟨hfB, hfe, hfmax⟩ := M.lastVisible_eq_some_iff.mp h
    have hset : M.causalPastOn B e = M.causalPastOn B f := by
      ext g
      rw [M.mem_causalPastOn, M.mem_causalPastOn]
      constructor
      · rintro ⟨hgB, hge⟩
        exact ⟨hgB, M.causalLe_of_localLe (hfmax g hgB hge)⟩
      · rintro ⟨hgB, hgf⟩
        exact ⟨hgB, M.causalLe_trans hgf hfe⟩
    rw [hset]
    have hidx : (M.causalPastOn B f).card = M.localIndex f := by
      unfold localIndex
      rw [hfB]
    rw [hidx, ← hfB, M.nthEvent_localIndex f]

/-- If `(M.causalPastOn B e).card > 0`, then `M.nthEvent B (M.causalPastOn B e).card` is
defined and equals `M.lastVisible B e`. -/
theorem exists_nthEvent_of_causalPastOn_pos {B : L} {e : E}
    (hpos : 0 < (M.causalPastOn B e).card) :
    ∃ f : E, M.nthEvent B (M.causalPastOn B e).card = some f ∧ M.lastVisible B e = some f := by
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hpos
  obtain ⟨hgB, hge⟩ := M.mem_causalPastOn.mp hg
  have hisSome : (M.lastVisible B e).isSome := M.lastVisible_isSome_iff.mpr ⟨g, hgB, hge⟩
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hisSome
  refine ⟨f, ?_, hf⟩
  rw [← M.lastVisible_eq_nthEvent, hf]

/-- On the owner lifeline `A = pid e`, the causal past decomposes at the previous local
event `lastLocal e`. -/
theorem causalPastOn_self_eq_insert_of_lastLocal [DecidableEq E] {A : L} {e f : E}
    (he : M.pid e = A) (hf : M.lastLocal e = some f) :
    M.causalPastOn A e = insert e (M.causalPastOn A f) := by
  have hsucc : M.localSucc f e := M.lastLocal_eq_some_iff_localSucc.mp hf
  have hmax := (M.lastLocal_eq_some_iff_max.mp hf).2
  ext g
  rw [Finset.mem_insert, M.mem_causalPastOn, M.mem_causalPastOn]
  constructor
  · rintro ⟨hgA, hge⟩
    by_cases hgeq : g = e
    · exact Or.inl hgeq
    · refine Or.inr ⟨hgA, ?_⟩
      have hglt : M.localLt g e :=
        ⟨(M.causalLe_same_pid_iff_localLe (hgA.trans he.symm)).mp hge, hgeq⟩
      exact M.causalLe_of_localLe (hmax g hglt)
  · rintro (rfl | ⟨hgA, hgf⟩)
    · exact ⟨he, M.causalLe_refl _⟩
    · exact ⟨hgA, M.causalLe_trans hgf (M.causalLe_of_localSucc hsucc)⟩

/-- When `e` is the first event on lifeline `A`, `M.causalPastOn A e = {e}`. -/
theorem causalPastOn_self_eq_singleton_of_lastLocal_none {A : L} {e : E}
    (he : M.pid e = A) (hnone : M.lastLocal e = none) :
    M.causalPastOn A e = {e} := by
  have hno := M.lastLocal_eq_none_iff.mp hnone
  ext g
  rw [Finset.mem_singleton, M.mem_causalPastOn]
  constructor
  · rintro ⟨hgA, hge⟩
    by_contra hne
    have hlt : M.localLt g e :=
      ⟨(M.causalLe_same_pid_iff_localLe (hgA.trans he.symm)).mp hge, hne⟩
    exact hno g hlt
  · rintro rfl
    exact ⟨he, M.causalLe_refl _⟩

/-- If `M.lastLocal e = some f`, then `M.localIndex e = M.localIndex f + 1`. -/
theorem localIndex_of_lastLocal_some {e f : E} (hf : M.lastLocal e = some f) :
    M.localIndex e = M.localIndex f + 1 := by
  classical
  have hsucc : M.localSucc f e := M.lastLocal_eq_some_iff_localSucc.mp hf
  have hpid : M.pid f = M.pid e := M.localSucc_pid hsucc
  have he_not : e ∉ M.causalPastOn (M.pid e) f := by
    intro hmem
    have hle : M.causalLe e f := (M.mem_causalPastOn.mp hmem).2
    have hfe : M.causalLt f e := M.causalLt_of_localLt (M.localLt_of_localSucc hsucc)
    exact hfe.2 (M.causalLe_antisymm hfe.1 hle)
  unfold localIndex
  rw [M.causalPastOn_self_eq_insert_of_lastLocal rfl hf, Finset.card_insert_of_notMem he_not, hpid]

/-- `M.localIndex e = 1` iff `e` has no previous local event. -/
theorem localIndex_eq_one_iff_lastLocal_none {e : E} :
    M.localIndex e = 1 ↔ M.lastLocal e = none := by
  constructor
  · intro h1
    cases h : M.lastLocal e with
    | none => rfl
    | some f =>
      have hinc := M.localIndex_of_lastLocal_some h
      have hpos := M.localIndex_pos f
      omega
  · intro hnone
    unfold localIndex
    rw [M.causalPastOn_self_eq_singleton_of_lastLocal_none rfl hnone, Finset.card_singleton]

/-- A previous local event exists iff `1 < M.localIndex e` (`main.tex:748`). -/
theorem one_lt_localIndex_iff_lastLocal_isSome {e : E} :
    1 < M.localIndex e ↔ (M.lastLocal e).isSome := by
  have hpos := M.localIndex_pos e
  cases h : M.lastLocal e with
  | none =>
    have h1 := M.localIndex_eq_one_iff_lastLocal_none.mpr h
    simp [h1]
  | some f =>
    have hinc := M.localIndex_of_lastLocal_some h
    have hfpos := M.localIndex_pos f
    simp only [Option.isSome_some, iff_true]
    omega

/-! ### Causal-past decomposition for non-receive and receive events -/

omit [Fintype E] in
/-- Two downward-closed finite subsets on a single lifeline are nested by inclusion
(`main.tex:953-955`). -/
theorem downwardClosed_subset_or_subset {B : L} {S₁ S₂ : Finset E}
    (hB₁ : ∀ x ∈ S₁, M.pid x = B)
    (hB₂ : ∀ x ∈ S₂, M.pid x = B)
    (hdc₁ : ∀ x ∈ S₁, ∀ y : E, M.localLe y x → y ∈ S₁)
    (hdc₂ : ∀ x ∈ S₂, ∀ y : E, M.localLe y x → y ∈ S₂) :
    S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
  by_cases hsub : S₁ ⊆ S₂
  · exact Or.inl hsub
  · right
    rw [Finset.not_subset] at hsub
    obtain ⟨x, hx₁, hx₂⟩ := hsub
    intro y hy₂
    have hpid : M.pid x = M.pid y := (hB₁ x hx₁).trans (hB₂ y hy₂).symm
    rcases M.localLe_total hpid with hxy | hyx
    · exact (hx₂ (hdc₂ y hy₂ x hxy)).elim
    · exact hdc₁ x hx₁ y hyx

omit [Fintype E] in
/-- Union of two downward-closed subsets on a lifeline: the larger cardinality wins
(`main.tex:953-955`). -/
theorem union_downwardClosed_eq [DecidableEq E] {B : L} {S₁ S₂ : Finset E}
    (hB₁ : ∀ x ∈ S₁, M.pid x = B)
    (hB₂ : ∀ x ∈ S₂, M.pid x = B)
    (hdc₁ : ∀ x ∈ S₁, ∀ y : E, M.localLe y x → y ∈ S₁)
    (hdc₂ : ∀ x ∈ S₂, ∀ y : E, M.localLe y x → y ∈ S₂) :
    (S₁ ∪ S₂).card = max S₁.card S₂.card ∧
      (S₁.card < S₂.card → S₁ ∪ S₂ = S₂) ∧
      (S₂.card ≤ S₁.card → S₁ ∪ S₂ = S₁) := by
  rcases M.downwardClosed_subset_or_subset hB₁ hB₂ hdc₁ hdc₂ with h₁₂ | h₂₁
  · have hun : S₁ ∪ S₂ = S₂ := Finset.union_eq_right.mpr h₁₂
    have hle : S₁.card ≤ S₂.card := Finset.card_le_card h₁₂
    refine ⟨by rw [hun, max_eq_right hle], fun _ ↦ hun, fun hge ↦ ?_⟩
    have heq : S₁ = S₂ := Finset.eq_of_subset_of_card_le h₁₂ hge
    rw [hun, heq]
  · have hun : S₁ ∪ S₂ = S₁ := Finset.union_eq_left.mpr h₂₁
    have hle : S₂.card ≤ S₁.card := Finset.card_le_card h₂₁
    refine ⟨by rw [hun, max_eq_left hle], fun hlt ↦ (not_lt_of_ge hle hlt).elim, fun _ ↦ hun⟩

/-- For a non-receive event `e` on `A` and another lifeline `B ≠ A`, the causal past on `B`
equals the previous local event's causal past on `B` (or `∅` if `e` is first on `A`)
(`main.tex:913-914`). -/
theorem causalPastOn_nonrecv_other {A B : L} {e : E}
    (he : M.pid e = A) (hne : B ≠ A) (hkind : M.kind e ≠ .recv) :
    M.causalPastOn B e =
      match M.lastLocal e with
      | some ePrev => M.causalPastOn B ePrev
      | none => ∅ := by
  cases hl : M.lastLocal e with
  | none =>
    ext f
    simp only [Finset.notMem_empty, iff_false]
    intro hf
    obtain ⟨hfB, hfe⟩ := M.mem_causalPastOn.mp hf
    rcases M.causalLe_iff_eq_or_exists_pred.mp hfe with rfl | ⟨g, _, hge⟩
    · exact hne (hfB.symm.trans he)
    · rcases hge with hloc | hmsg
      · exact M.lastLocal_eq_none_iff.mp hl g (M.localLt_of_localSucc hloc)
      · exact M.not_msg_of_kind_ne_recv hkind hmsg
  | some ePrev =>
    have hsucc : M.localSucc ePrev e := M.lastLocal_eq_some_iff_localSucc.mp hl
    ext f
    rw [M.mem_causalPastOn, M.mem_causalPastOn]
    constructor
    · rintro ⟨hfB, hfe⟩
      refine ⟨hfB, ?_⟩
      rcases M.causalLe_iff_eq_or_exists_pred.mp hfe with rfl | ⟨g, hfg, hge⟩
      · exact (hne (hfB.symm.trans he)).elim
      · rcases hge with hloc | hmsg
        · have hg : g = ePrev := M.localSucc_unique_left hloc hsucc
          exact hg ▸ hfg
        · exact (M.not_msg_of_kind_ne_recv hkind hmsg).elim
    · rintro ⟨hfB, hfp⟩
      exact ⟨hfB, M.causalLe_trans hfp (M.causalLe_of_localSucc hsucc)⟩

/-- For a receive event `e` on `A` with matching send `s`, and any lifeline `B ≠ A`,
the causal past on `B` is the union of `e`'s previous local causal past on `B` and `s`'s
causal past on `B` (`main.tex:948-956`). -/
theorem causalPastOn_recv_other [DecidableEq E] {A B : L} {e s : E}
    (he : M.pid e = A) (hne : B ≠ A) (hmsg : M.msg s e) :
    M.causalPastOn B e =
      (match M.lastLocal e with
       | some ePrev => M.causalPastOn B ePrev
       | none => ∅) ∪ M.causalPastOn B s := by
  have hrecv : M.kind e = .recv := M.msg_kind_recv hmsg
  cases hl : M.lastLocal e with
  | none =>
    simp only [Finset.empty_union]
    ext f
    rw [M.mem_causalPastOn, M.mem_causalPastOn]
    constructor
    · rintro ⟨hfB, hfe⟩
      refine ⟨hfB, ?_⟩
      rcases M.causalLe_iff_eq_or_exists_pred.mp hfe with rfl | ⟨g, hfg, hge⟩
      · exact (hne (hfB.symm.trans he)).elim
      · rcases hge with hloc | hmsg'
        · exact (M.lastLocal_eq_none_iff.mp hl g (M.localLt_of_localSucc hloc)).elim
        · have hg : g = s :=
            (M.matchingSend_unique hrecv hmsg').trans (M.matchingSend_unique hrecv hmsg).symm
          exact hg ▸ hfg
    · rintro ⟨hfB, hfs⟩
      exact ⟨hfB, M.causalLe_trans hfs (M.causalLe_of_msg hmsg)⟩
  | some ePrev =>
    have hsucc : M.localSucc ePrev e := M.lastLocal_eq_some_iff_localSucc.mp hl
    ext f
    rw [Finset.mem_union, M.mem_causalPastOn, M.mem_causalPastOn, M.mem_causalPastOn]
    constructor
    · rintro ⟨hfB, hfe⟩
      rcases M.causalLe_iff_eq_or_exists_pred.mp hfe with rfl | ⟨g, hfg, hge⟩
      · exact (hne (hfB.symm.trans he)).elim
      · rcases hge with hloc | hmsg'
        · have hg : g = ePrev := M.localSucc_unique_left hloc hsucc
          exact Or.inl ⟨hfB, hg ▸ hfg⟩
        · have hg : g = s :=
            (M.matchingSend_unique hrecv hmsg').trans (M.matchingSend_unique hrecv hmsg).symm
          exact Or.inr ⟨hfB, hg ▸ hfg⟩
    · rintro (⟨hfB, hfp⟩ | ⟨hfB, hfs⟩)
      · exact ⟨hfB, M.causalLe_trans hfp (M.causalLe_of_localSucc hsucc)⟩
      · exact ⟨hfB, M.causalLe_trans hfs (M.causalLe_of_msg hmsg)⟩

/-- Any `A`-event causally visible to the matching send `s` of a receive event `e` on `A`
already precedes `e` locally (`main.tex:957-963`). -/
theorem causalPastOn_send_subset_prev {A : L} {e s : E}
    (he : M.pid e = A) (hmsg : M.msg s e) :
    M.causalPastOn A s ⊆
      match M.lastLocal e with
      | some ePrev => M.causalPastOn A ePrev
      | none => ∅ := by
  intro a ha
  obtain ⟨haA, has⟩ := M.mem_causalPastOn.mp ha
  have hae : M.causalLt a e := M.causalLt_of_le_of_lt has (M.causalLt_of_msg hmsg)
  have halt : M.localLt a e := (M.causalLt_same_pid_iff_localLt (haA.trans he.symm)).mp hae
  cases hl : M.lastLocal e with
  | none =>
    exact (M.lastLocal_eq_none_iff.mp hl a halt).elim
  | some ePrev =>
    have hmax := (M.lastLocal_eq_some_iff_max.mp hl).2
    exact M.mem_causalPastOn.mpr ⟨haA, M.causalLe_of_localLe (hmax a halt)⟩

/-- Corollary of `causalPastOn_send_subset_prev`: the sender's clock on `A` never exceeds
the receiver's local clock on `A` before the receive (`main.tex:961`). -/
theorem card_causalPastOn_send_le_prev {A : L} {e s : E}
    (he : M.pid e = A) (hmsg : M.msg s e) :
    (M.causalPastOn A s).card ≤
      match M.lastLocal e with
      | some ePrev => (M.causalPastOn A ePrev).card
      | none => 0 := by
  have hsub := M.causalPastOn_send_subset_prev he hmsg
  cases hl : M.lastLocal e with
  | none =>
    rw [hl] at hsub
    simpa using Finset.card_le_card hsub
  | some ePrev =>
    rw [hl] at hsub
    exact Finset.card_le_card hsub

end FiniteCounting

section LinearExtensions

variable {L : Type u} {E : Type v} {Var : Type w} {Val : Type z}
variable (M : MSC L E Var Val)

/-! ### Causally closed prefixes and linear extensions -/

/-- A list of events `l` is a *causally closed prefix* (`main.tex:697-698`) if it has no
duplicate events and every strict causal predecessor of an event in `l` appears strictly
earlier in `l`. -/
def IsCausalPrefix (l : List E) : Prop :=
  l.Nodup ∧ ∀ ⦃e f : E⦄, f ∈ l → M.causalLe e f → e ∈ l ∧
    ∀ (i j : Fin l.length), l[i] = e → l[j] = f → i.1 ≤ j.1

/-- Characterization of `M.IsCausalPrefix`. -/
theorem isCausalPrefix_iff {l : List E} :
    M.IsCausalPrefix l ↔
      l.Nodup ∧ ∀ ⦃e f : E⦄, f ∈ l → M.causalLe e f → e ∈ l ∧
        ∀ (i j : Fin l.length), l[i] = e → l[j] = f → i.1 ≤ j.1 :=
  Iff.rfl

/-- A *linear extension* of the causal order of `M` (`main.tex:697, 996`) is a causally
closed prefix containing every event of `M`. -/
def IsLinearExtension (ord : List E) : Prop :=
  M.IsCausalPrefix ord ∧ ∀ e : E, e ∈ ord

/-- Characterization of `M.IsLinearExtension`. -/
theorem isLinearExtension_iff {ord : List E} :
    M.IsLinearExtension ord ↔ M.IsCausalPrefix ord ∧ ∀ e : E, e ∈ ord :=
  Iff.rfl

/-- Every linear extension is a causally closed prefix. -/
theorem IsLinearExtension.isCausalPrefix {M : MSC L E Var Val} {ord : List E}
    (h : M.IsLinearExtension ord) : M.IsCausalPrefix ord :=
  h.1

/-- Every event of `M` occurs in a linear extension. -/
theorem IsLinearExtension.mem {M : MSC L E Var Val} {ord : List E}
    (h : M.IsLinearExtension ord) (e : E) : e ∈ ord :=
  h.2 e

/-- The empty list is a causally closed prefix. -/
theorem isCausalPrefix_nil : M.IsCausalPrefix [] := by
  refine ⟨List.nodup_nil, fun _ _ hf _ ↦ (List.not_mem_nil hf).elim⟩

/-- If `pre ++ [e]` is a causally closed prefix, then so is `pre`. -/
theorem isCausalPrefix_of_append_singleton {pre : List E} {e : E}
    (h : M.IsCausalPrefix (pre ++ [e])) : M.IsCausalPrefix pre := by
  obtain ⟨hnodup, hcl⟩ := h
  have hnodup_pre : pre.Nodup := (List.nodup_append.mp hnodup).1
  refine ⟨hnodup_pre, fun x y hy hxy ↦ ?_⟩
  have hy' : y ∈ pre ++ [e] := List.mem_append_left [e] hy
  obtain ⟨hx', hord⟩ := hcl hy' hxy
  have hx_pre : x ∈ pre := by
    rcases List.mem_append.mp hx' with h1 | h2
    · exact h1
    · have hxe : x = e := List.mem_singleton.mp h2
      obtain ⟨j, hj_pre, hj⟩ := List.getElem_of_mem hy
      have hi_lt : pre.length < (pre ++ [e]).length := by simp
      have hj_lt : j < (pre ++ [e]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hi_eq : (pre ++ [e])[pre.length]'hi_lt = x := by
        simp [hxe]
      have hj_eq : (pre ++ [e])[j]'hj_lt = y := by
        rw [List.getElem_append_left hj_pre]
        exact hj
      have hle : pre.length ≤ j := hord ⟨pre.length, hi_lt⟩ ⟨j, hj_lt⟩ hi_eq hj_eq
      omega
  refine ⟨hx_pre, fun i j hi hj ↦ ?_⟩
  have hi_lt : i.1 < (pre ++ [e]).length := by
    simp only [List.length_append, List.length_singleton]
    omega
  have hj_lt : j.1 < (pre ++ [e]).length := by
    simp only [List.length_append, List.length_singleton]
    omega
  have hi' : (pre ++ [e])[i.1]'hi_lt = x := by
    rw [List.getElem_append_left i.isLt]
    exact hi
  have hj' : (pre ++ [e])[j.1]'hj_lt = y := by
    rw [List.getElem_append_left j.isLt]
    exact hj
  exact hord ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩ hi' hj'

/-- If `pre ++ [e]` is a causally closed prefix, then `e ∉ pre` and every strict causal
predecessor of `e` already lies in `pre`. -/
theorem not_mem_and_causalLt_mem_of_append_singleton {pre : List E} {e : E}
    (h : M.IsCausalPrefix (pre ++ [e])) :
    e ∉ pre ∧ ∀ ⦃f : E⦄, M.causalLt f e → f ∈ pre := by
  obtain ⟨hnodup, hcl⟩ := h
  have he_not : e ∉ pre := by
    intro hmem
    exact (List.nodup_append.mp hnodup).2.2 e hmem e (List.mem_singleton_self e) rfl
  refine ⟨he_not, fun f hfe ↦ ?_⟩
  have he_mem : e ∈ pre ++ [e] := List.mem_append_right pre (List.mem_singleton_self e)
  obtain ⟨hf_mem, _⟩ := hcl he_mem hfe.1
  rcases List.mem_append.mp hf_mem with h1 | h2
  · exact h1
  · exact (hfe.2 (List.mem_singleton.mp h2)).elim

/-- Every prefix `l.take k` of a causally closed prefix `l` is causally closed. -/
theorem isCausalPrefix_take {l : List E} (h : M.IsCausalPrefix l) (k : ℕ) :
    M.IsCausalPrefix (l.take k) := by
  obtain ⟨hnodup, hcl⟩ := h
  refine ⟨hnodup.take, fun x y hy hxy ↦ ?_⟩
  obtain ⟨j, hj_take, hj⟩ := List.getElem_of_mem hy
  have hj_lt_l : j < l.length := by
    rw [List.length_take] at hj_take
    omega
  have hj_lt_k : j < k := by
    rw [List.length_take] at hj_take
    omega
  have hy_l_eq : l[j]'hj_lt_l = y := by
    simpa [List.getElem_take] using hj
  have hy_l : y ∈ l := hy_l_eq ▸ List.getElem_mem hj_lt_l
  obtain ⟨hx_l, hord⟩ := hcl hy_l hxy
  obtain ⟨i, hi_lt_l, hi_l⟩ := List.getElem_of_mem hx_l
  have hij : i ≤ j := hord ⟨i, hi_lt_l⟩ ⟨j, hj_lt_l⟩ hi_l hy_l_eq
  have hi_lt_take : i < (l.take k).length := by
    rw [List.length_take]
    omega
  have hx_take : x ∈ l.take k := by
    have : (l.take k)[i]'hi_lt_take = x := by
      simpa [List.getElem_take] using hi_l
    exact this ▸ List.getElem_mem hi_lt_take
  refine ⟨hx_take, fun i' j' hi' hj' ↦ ?_⟩
  have hi'_lt : i'.1 < l.length := by
    have h1 := i'.isLt
    have h2 : (l.take k).length = min k l.length := List.length_take
    omega
  have hj'_lt : j'.1 < l.length := by
    have h1 := j'.isLt
    have h2 : (l.take k).length = min k l.length := List.length_take
    omega
  exact hord ⟨i'.1, hi'_lt⟩ ⟨j'.1, hj'_lt⟩
    (by simpa [List.getElem_take] using hi') (by simpa [List.getElem_take] using hj')

/-- In a causally closed prefix `pre ++ [e]` with `pid e = A`, the `A`-events appearing in
`pre` are precisely those strictly preceding `e` locally. -/
theorem mem_prefix_same_pid_iff_localLt {pre : List E} {e f : E}
    (h : M.IsCausalPrefix (pre ++ [e])) (hpid : M.pid f = M.pid e) :
    f ∈ pre ↔ M.localLt f e := by
  obtain ⟨he_not, hpred⟩ := M.not_mem_and_causalLt_mem_of_append_singleton h
  have hpre := M.isCausalPrefix_of_append_singleton h
  constructor
  · intro hf
    rcases M.localLt_or_eq_or_localGt hpid with hlt | rfl | hgt
    · exact hlt
    · exact (he_not hf).elim
    · have he_in : e ∈ pre := (hpre.2 hf (M.causalLe_of_localLe hgt.1)).1
      exact (he_not he_in).elim
  · intro hlt
    exact hpred (M.causalLt_of_localLt hlt)

/-- Every nonempty finite set of events contains a causally maximal element. -/
private theorem exists_causal_maximal (S : Finset E) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, ¬ M.causalLt m x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hms, hmmax⟩ := ih hs
      by_cases hma : M.causalLt m a
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx hax ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact M.causalLt_irrefl _ hax
        · exact hmmax x hxs (M.causalLt_trans hma hax)
      · refine ⟨m, Finset.mem_insert_of_mem hms, fun x hx hmx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hma hmx
        · exact hmmax x hxs hmx
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨a, Finset.mem_singleton_self a, fun x hx hax ↦ ?_⟩
      rw [Finset.mem_singleton.mp hx] at hax
      exact M.causalLt_irrefl a hax

/-- Existence of a linear extension for every finite MSC (`main.tex:697, 996`). -/
theorem exists_linearExtension : ∃ ord : List E, M.IsLinearExtension ord := by
  classical
  have : Finite E := M.finite_events
  have : Fintype E := Fintype.ofFinite E
  -- Build a causally closed prefix covering any downward-closed finset by induction on card.
  have hbuild : ∀ (n : ℕ) (S : Finset E), S.card = n →
      (∀ ⦃e f : E⦄, f ∈ S → M.causalLe e f → e ∈ S) →
      ∃ l : List E, M.IsCausalPrefix l ∧ ∀ x : E, x ∈ l ↔ x ∈ S := by
    intro n
    induction n with
    | zero =>
      intro S hcard _
      have hempty : S = ∅ := Finset.card_eq_zero.mp hcard
      refine ⟨[], M.isCausalPrefix_nil, fun x ↦ ?_⟩
      simp [hempty]
    | succ n ih =>
      intro S hcard hdown
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmS, hmmax⟩ := M.exists_causal_maximal S hne
      let S' : Finset E := S.erase m
      have hcard' : S'.card = n := by
        rw [Finset.card_erase_of_mem hmS, hcard]
        omega
      have hdown' : ∀ ⦃e f : E⦄, f ∈ S' → M.causalLe e f → e ∈ S' := by
        intro e f hf hef
        have hfS : f ∈ S := Finset.mem_of_mem_erase hf
        have hfm : f ≠ m := Finset.ne_of_mem_erase hf
        have heS : e ∈ S := hdown hfS hef
        refine Finset.mem_erase.mpr ⟨?_, heS⟩
        rintro rfl
        exact hmmax f hfS ⟨hef, hfm.symm⟩
      obtain ⟨l, hlpref, hlmem⟩ := ih S' hcard' hdown'
      have hm_not_l : m ∉ l := by
        intro hml
        exact (Finset.notMem_erase m S) ((hlmem m).mp hml)
      refine ⟨l ++ [m], ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hlpref.1, List.nodup_singleton m, fun x hx y hy hxy ↦ ?_⟩
          have hym : y = m := List.mem_singleton.mp hy
          subst hxy
          subst hym
          exact hm_not_l hx
        · intro x y hy hxy
          have hyS : y ∈ S := by
            rcases List.mem_append.mp hy with h1 | h2
            · exact Finset.mem_of_mem_erase ((hlmem y).mp h1)
            · exact (List.mem_singleton.mp h2) ▸ hmS
          have hxS : x ∈ S := hdown hyS hxy
          have hx_in : x ∈ l ++ [m] := by
            by_cases hxm : x = m
            · exact List.mem_append_right l (List.mem_singleton.mpr hxm)
            · exact List.mem_append_left [m] ((hlmem x).mpr (Finset.mem_erase.mpr ⟨hxm, hxS⟩))
          refine ⟨hx_in, fun i j hi hj ↦ ?_⟩
          by_cases hjm : j.1 = l.length
          · have hi_le : i.1 ≤ l.length := by
              have := i.isLt
              simp only [List.length_append, List.length_singleton] at this
              omega
            omega
          · have hj_lt : j.1 < l.length := by
              have := j.isLt
              simp only [List.length_append, List.length_singleton] at this
              omega
            have hy_l : y ∈ l := by
              have : l[j.1]'hj_lt = y := by
                rw [← List.getElem_append_left hj_lt]
                exact hj
              exact this ▸ List.getElem_mem hj_lt
            have hx_l_and := hlpref.2 hy_l hxy
            by_cases him : i.1 = l.length
            · have hxm : x = m := by
                rw [← hi]
                simp [him]
              exact (hm_not_l (hxm ▸ hx_l_and.1)).elim
            · have hi_lt : i.1 < l.length := by
                have := i.isLt
                simp only [List.length_append, List.length_singleton] at this
                omega
              exact hx_l_and.2 ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩
                (by simpa [List.getElem_append_left hi_lt] using hi)
                (by simpa [List.getElem_append_left hj_lt] using hj)
      · intro x
        rw [List.mem_append, List.mem_singleton, hlmem x, Finset.mem_erase]
        by_cases hxm : x = m
        · subst hxm
          simp [hmS]
        · simp [hxm]
  obtain ⟨ord, hpref, hmem⟩ := hbuild (Finset.univ : Finset E).card Finset.univ rfl
    (fun _ _ _ _ ↦ Finset.mem_univ _)
  exact ⟨ord, hpref, fun e ↦ (hmem e).mpr (Finset.mem_univ e)⟩

end LinearExtensions

end MSC

end Papers.arxiv_2605_20923
