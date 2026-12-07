module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Zheng Han, Umang Mathur, "Fixed
   Parameter Tractable Linearizability Monitoring", arXiv:2509.05586,
   https://arxiv.org/abs/2509.05586, DOI: https://doi.org/10.1145/3808315. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import PaperLib.Computability.FormalLanguage.LanguageReachability
public import PaperLib.Order.Interval.IntervalOrderIdeals

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Preliminaries, Histories, Linearizability, and the Frontier Graph

Core concurrent-execution and language-reachability infrastructure for *Fixed Parameter Tractable
Linearizability Monitoring* (`arXiv:2509.05586`, Sections 2 and 3) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Operations, histories, happens-before, and sequential specifications (§2)**:
   `Operation`, `AbstractOp`, `History`, `History.WellFormed`, `History.IsSequential`,
   `happensBefore` (`<_H`), `ADTSpec`, `PointLinearization`, `OrderLinearization`,
   `IsPointLinearizable`, and `IsOrderLinearizable`.
2. **Ideals, frontiers, and the frontier graph `G_H` (§3)**:
   `historyIdeals`, `historyFrontier`, `frontierGraph`, `isGradedPermDAG_frontierGraph`,
   **Proposition 3.1** (`prop_3_1_order_walk_correspondence` and
   `prop_3_1_point_walk_correspondence`), **Corollary 3.2**
   (`cor_3_2_orderLinearizable_iff_languageReachable` and
   `cor_3_2_pointLinearizable_iff_languageReachable`), and **Lemma 3.3**
   (`lem_3_3_frontierGraph_size`: `|N_H| ≤ 1 + n * 2 ^ (k - 1)` and
   `|E_H| ≤ n * k * 2 ^ (k - 1)`).
3. **Boundary witnesses for cross-process endpoint ties and empty histories**:
   `not_pointLinearizable_of_frontierReachable_endpoint_tie` and `empty_history_no_positive_walk`.
-/

public section

namespace Papers.arxiv_2509_05586

open PaperLib
open PaperLib.IntervalOrder
open PaperLib.FormalLanguage

section OperationsAndHistories

variable {Id P M Arg Ret : Type*}

/-- Abstract ADT alphabet symbol `m(v_i)_{v_r} ∈ Σ_D` (`prelim.tex:46-48`). -/
@[ext]
structure AbstractOp (M Arg Ret : Type*) where
  /-- Invoked method name `m ∈ M`. -/
  method : M
  /-- Input argument `v_i`. -/
  arg : Arg
  /-- Return value `v_r`. -/
  ret : Ret
  deriving DecidableEq

/-- Concrete timestamped operation `(id, p, m, v_i, v_r, t_inv, t_res)` with rational invocation
and response timestamps `inv < res` (`prelim.tex:50-53`). -/
@[ext]
structure Operation (Id P M Arg Ret : Type*) where
  /-- Unique operation identifier. -/
  id : Id
  /-- Executing process/thread identifier `p ∈ P`. -/
  proc : P
  /-- Invoked method name `m ∈ M`. -/
  method : M
  /-- Input argument `v_i`. -/
  arg : Arg
  /-- Return value `v_r`. -/
  ret : Ret
  /-- Rational invocation timestamp `inv(o)`. -/
  inv : ℚ
  /-- Rational response timestamp `res(o)`. -/
  res : ℚ
  /-- Strict interval condition `inv(o) < res(o)`. -/
  inv_lt_res : inv < res
  deriving DecidableEq

/-- Abstract alphabet projection `abs(o) = m(v_i)_{v_r}` (`prelim.tex:52`). -/
@[expose]
def Operation.abs (o : Operation Id P M Arg Ret) : AbstractOp M Arg Ret :=
  ⟨o.method, o.arg, o.ret⟩

@[simp]
theorem Operation.abs_method (o : Operation Id P M Arg Ret) : o.abs.method = o.method :=
  rfl

@[simp]
theorem Operation.abs_arg (o : Operation Id P M Arg Ret) : o.abs.arg = o.arg :=
  rfl

@[simp]
theorem Operation.abs_ret (o : Operation Id P M Arg Ret) : o.abs.ret = o.ret :=
  rfl

@[simp]
theorem Operation.abs_mk (id : Id) (proc : P) (m : M) (arg : Arg) (ret : Ret)
    (inv res : ℚ) (h : inv < res) :
    (Operation.mk id proc m arg ret inv res h).abs = ⟨m, arg, ret⟩ :=
  rfl

/-- Underlying closed-endpoint strict interval `[inv(o), res(o)]` of an operation. -/
@[expose]
def Operation.toStrictInterval (o : Operation Id P M Arg Ret) : StrictInterval ℚ :=
  ⟨o.inv, o.res, o.inv_lt_res⟩

/-- Closed rational execution interval `[inv(o), res(o)] ⊆ ℚ`. -/
def Operation.closedInterval (o : Operation Id P M Arg Ret) : Set ℚ :=
  Set.Icc o.inv o.res

/-- Concurrent execution history `H`: a finite set of concrete operations (`prelim.tex:54`). -/
abbrev History (Id P M Arg Ret : Type*) := Finset (Operation Id P M Arg Ret)

/-- Happens-before relation `o₁ <_H o₂` iff `res(o₁) < inv(o₂)` (`prelim.tex:68`), defined as
`PaperLib.IntervalOrder.precedes Operation.toStrictInterval`. -/
@[expose]
def happensBefore : Operation Id P M Arg Ret → Operation Id P M Arg Ret → Prop :=
  precedes Operation.toStrictInterval

/-- Characterization of `happensBefore` via endpoints: `o₁ <_H o₂ ↔ o₁.res < o₂.inv`. -/
@[simp]
theorem happensBefore_iff {o₁ o₂ : Operation Id P M Arg Ret} :
    happensBefore o₁ o₂ ↔ o₁.res < o₂.inv :=
  precedes_iff

/-- `happensBefore` is irreflexive. -/
theorem happensBefore_irrefl (o : Operation Id P M Arg Ret) : ¬ happensBefore o o :=
  precedes_irrefl Operation.toStrictInterval o

/-- `happensBefore` is transitive. -/
theorem happensBefore_trans {o₁ o₂ o₃ : Operation Id P M Arg Ret}
    (h₁₂ : happensBefore o₁ o₂) (h₂₃ : happensBefore o₂ o₃) : happensBefore o₁ o₃ :=
  precedes_trans (iv := Operation.toStrictInterval) h₁₂ h₂₃

/-- `happensBefore` is asymmetric. -/
theorem happensBefore_asymm {o₁ o₂ : Operation Id P M Arg Ret}
    (h₁₂ : happensBefore o₁ o₂) : ¬ happensBefore o₂ o₁ :=
  precedes_asymm (iv := Operation.toStrictInterval) h₁₂

/-- `happensBefore` is a Fishburn `(2 + 2)`-free interval order (`prelim.tex:68`,
`lang-reachability.tex:120-124`). -/
theorem isIntervalOrder_happensBefore :
    Relation.IsIntervalOrder (happensBefore : Operation Id P M Arg Ret → _ → Prop) :=
  isIntervalOrder_precedes Operation.toStrictInterval

/-- Disjointness of closed execution intervals `[inv(o₁), res(o₁)]` and `[inv(o₂), res(o₂)]` is
equivalent to `o₁ <_H o₂ ∨ o₂ <_H o₁`. -/
theorem disjoint_closedInterval_iff_happensBefore {o₁ o₂ : Operation Id P M Arg Ret} :
    Disjoint o₁.closedInterval o₂.closedInterval ↔
      happensBefore o₁ o₂ ∨ happensBefore o₂ o₁ := by
  rw [Set.disjoint_iff, happensBefore_iff, happensBefore_iff]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h₂₁, h₁₂⟩
    let t : ℚ := max o₁.inv o₂.inv
    have ht₁ : t ∈ o₁.closedInterval :=
      ⟨le_max_left _ _, max_le (le_of_lt o₁.inv_lt_res) h₂₁⟩
    have ht₂ : t ∈ o₂.closedInterval :=
      ⟨le_max_right _ _, max_le h₁₂ (le_of_lt o₂.inv_lt_res)⟩
    exact h ⟨ht₁, ht₂⟩
  · rintro (h₁₂ | h₂₁) x ⟨⟨hx₁_lo, hx₁_hi⟩, ⟨hx₂_lo, hx₂_hi⟩⟩
    · linarith
    · linarith

/-- Well-formedness of a history `H` (`prelim.tex:54-56`): distinct operations have distinct IDs,
and distinct operations on the same process have disjoint execution intervals. -/
structure History.WellFormed (H : History Id P M Arg Ret) : Prop where
  /-- Operation IDs uniquely identify operations in `H`. -/
  id_inj : ∀ o₁ ∈ H, ∀ o₂ ∈ H, o₁.id = o₂.id → o₁ = o₂
  /-- Distinct operations on the same process are strictly ordered in time. -/
  proc_disjoint : ∀ o₁ ∈ H, ∀ o₂ ∈ H, o₁ ≠ o₂ → o₁.proc = o₂.proc →
    happensBefore o₁ o₂ ∨ happensBefore o₂ o₁

/-- Every well-formed history satisfies `PaperLib.IntervalOrder.IsChainDisjoint` with respect to
process coloring `Operation.proc`. -/
theorem History.WellFormed.isChainDisjoint {H : History Id P M Arg Ret} (hH : H.WellFormed) :
    IsChainDisjoint Operation.toStrictInterval Operation.proc H :=
  isChainDisjoint_iff.mpr hH.proc_disjoint

/-- Strict positivity of all timestamps in `H` (`inv(o) > 0`, `prelim.tex:44`). -/
@[expose]
def History.HasPositiveTimes (H : History Id P M Arg Ret) : Prop :=
  ∀ o ∈ H, (0 : ℚ) < o.inv

/-- Cross-process non-tie condition ensuring no response timestamp coincides with any invocation
timestamp (`res(o₁) ≠ inv(o₂)`). -/
@[expose]
def History.NoEndpointTie (H : History Id P M Arg Ret) : Prop :=
  ∀ o₁ ∈ H, ∀ o₂ ∈ H, o₁.res ≠ o₂.inv

/-- Characterization of `History.NoEndpointTie`. -/
theorem History.noEndpointTie_iff {H : History Id P M Arg Ret} :
    H.NoEndpointTie ↔ ∀ o₁ ∈ H, ∀ o₂ ∈ H, o₁.res ≠ o₂.inv :=
  Iff.rfl

/-- Active process finset `P_H = {proc(o) | o ∈ H}` (`prelim.tex:58`). -/
@[expose]
def History.procs [DecidableEq P] (H : History Id P M Arg Ret) : Finset P :=
  H.image Operation.proc

/-- Membership in `H.procs`. -/
theorem History.mem_procs_iff [DecidableEq P] {H : History Id P M Arg Ret} {p : P} :
    p ∈ H.procs ↔ ∃ o ∈ H, o.proc = p :=
  Finset.mem_image

/-- Active timestamp finset `T_H = {inv(o), res(o) | o ∈ H}` (`prelim.tex:58`). -/
def History.times (H : History Id P M Arg Ret) : Finset ℚ :=
  H.image Operation.inv ∪ H.image Operation.res

/-- Active abstract-operation alphabet `Γ_H = {abs(o) | o ∈ H}` (`prelim.tex:59`). -/
@[expose]
def History.alpha [DecidableEq M] [DecidableEq Arg] [DecidableEq Ret]
    (H : History Id P M Arg Ret) : Finset (AbstractOp M Arg Ret) :=
  H.image Operation.abs

/-- A history `H` is sequential if no two distinct operations in `H` have overlapping execution
intervals (`prelim.tex:60`). -/
def History.IsSequential (H : History Id P M Arg Ret) : Prop :=
  ∀ o₁ ∈ H, ∀ o₂ ∈ H, o₁ ≠ o₂ → happensBefore o₁ o₂ ∨ happensBefore o₂ o₁

/-- Sequential histories are totally ordered by `<_H` (`prelim.tex:70`). -/
theorem History.isSequential_iff_total_happensBefore {H : History Id P M Arg Ret} :
    H.IsSequential ↔ ∀ o₁ ∈ H, ∀ o₂ ∈ H, o₁ = o₂ ∨ happensBefore o₁ o₂ ∨ happensBefore o₂ o₁ := by
  constructor
  · intro hseq o₁ ho₁ o₂ ho₂
    by_cases heq : o₁ = o₂
    · exact Or.inl heq
    · exact Or.inr (hseq o₁ ho₁ o₂ ho₂ heq)
  · intro htot o₁ ho₁ o₂ ho₂ hne
    exact (htot o₁ ho₁ o₂ ho₂).resolve_left hne

end OperationsAndHistories

section SpecificationsAndLinearizability

variable {Id P M Arg Ret : Type*}

/-- Sequential ADT specification `D = (LTS, q_0)` inducing prefix-closed specification language
`traces = lts.traces init` (`prelim.tex:72-77`, `oodt.tex:29-39`). -/
structure ADTSpec (State Alpha : Type*) where
  /-- Underlying labeled transition system. -/
  lts : Cslib.LTS State Alpha
  /-- Initial ADT state `q_0`. -/
  init : State

/-- Prefix-closed sequential specification language `T̂_D = lts.traces init`. -/
@[expose]
def ADTSpec.seqSpec {State Alpha : Type*} (D : ADTSpec State Alpha) : Language Alpha :=
  D.lts.traces D.init

/-- Every `ADTSpec.seqSpec` is inhabited by `[]` and prefix-closed (`prelim.tex:75-77`). -/
theorem ADTSpec.isPrefixClosed_seqSpec {State Alpha : Type*} (D : ADTSpec State Alpha) :
    IsPrefixClosed D.seqSpec :=
  isPrefixClosed_traces D.lts D.init

/-- Strict open-interval linearization-point assignment `ℓ : H → ℚ` with `ℓ` injective on `H` and
`inv(o) < ℓ(o) < res(o)` for all `o ∈ H` (`prelim.tex:79`). -/
structure PointLinearization (H : History Id P M Arg Ret) where
  /-- Linearization timestamp `ℓ(o)` assigned to each operation. -/
  pt : Operation Id P M Arg Ret → ℚ
  /-- Distinct operations receive distinct linearization points. -/
  injOn : Set.InjOn pt H
  /-- Every linearization point lies strictly after invocation. -/
  inv_lt : ∀ o ∈ H, o.inv < pt o
  /-- Every linearization point lies strictly before response. -/
  lt_res : ∀ o ∈ H, pt o < o.res

/-- When `H` has positive invocation timestamps, every `PointLinearization` maps `H` into
`ℚ_{>0}`. -/
theorem PointLinearization.pos_of_hasPositiveTimes {H : History Id P M Arg Ret}
    (L : PointLinearization H) (hpos : H.HasPositiveTimes) {o : Operation Id P M Arg Ret}
    (ho : o ∈ H) : (0 : ℚ) < L.pt o :=
  (hpos o ho).trans (L.inv_lt o ho)

/-- Linear extension of `(H, <_H)`: a duplicate-free enumeration of `H` compatible with
`happensBefore`. -/
structure OrderLinearization (H : History Id P M Arg Ret) where
  /-- Linearized sequence of concrete operations. -/
  ops : List (Operation Id P M Arg Ret)
  /-- No operation appears more than once. -/
  nodup : ops.Nodup
  /-- Enumeration covers `H` exactly. -/
  mem_iff : ∀ o, o ∈ ops ↔ o ∈ H
  /-- No later element happens-before an earlier element. -/
  pairwise_not_hb : List.Pairwise (fun o₁ o₂ ↦ ¬ happensBefore o₂ o₁) ops

/-- Induced abstract operation word `tr_L` of an `OrderLinearization`. -/
@[expose]
def OrderLinearization.trace {H : History Id P M Arg Ret} (L : OrderLinearization H) :
    List (AbstractOp M Arg Ret) :=
  L.ops.map Operation.abs

/-- Expression of `L.trace` as `L.ops.map Operation.abs`. -/
theorem OrderLinearization.trace_eq {H : History Id P M Arg Ret} (L : OrderLinearization H) :
    L.trace = L.ops.map Operation.abs :=
  rfl

/-- Length of `L.ops` equals `H.card`. -/
theorem OrderLinearization.length_ops {H : History Id P M Arg Ret} (L : OrderLinearization H) :
    L.ops.length = H.card := by
  classical
  have htoFin : L.ops.toFinset = H := by
    ext o
    rw [List.mem_toFinset, L.mem_iff]
  calc
    L.ops.length = L.ops.toFinset.card := (List.toFinset_card_of_nodup L.nodup).symm
    _ = H.card := congrArg Finset.card htoFin

/-- In any `OrderLinearization`, `happensBefore L.ops[i] L.ops[j]` implies `i < j`. -/
theorem OrderLinearization.idx_lt_of_happensBefore {H : History Id P M Arg Ret}
    (L : OrderLinearization H) {i j : ℕ} (hi : i < L.ops.length) (hj : j < L.ops.length)
    (hhb : happensBefore L.ops[i] L.ops[j]) : i < j := by
  by_contra hge
  rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hji
  · exact happensBefore_irrefl _ hhb
  · have hnot := (List.pairwise_iff_getElem.mp L.pairwise_not_hb) j i hj hi hji
    exact hnot hhb

private noncomputable def sortFinsetByInjAux {α : Type*} [DecidableEq α] (f : α → ℚ) :
    ∀ (n : ℕ) (S : Finset α), S.card = n → List α
  | 0, _, _ => []
  | n + 1, S, hcard =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℚ := (S.image f).min' (hne.image f)
    have hex : ∃ x ∈ S, f x = m := Finset.mem_image.mp (Finset.min'_mem (S.image f) (hne.image f))
    let x₀ : α := Classical.choose hex
    have hx₀ : x₀ ∈ S := (Classical.choose_spec hex).1
    x₀ :: sortFinsetByInjAux f n (S.erase x₀) (by
      have := Finset.card_erase_add_one hx₀
      omega)

private theorem sortFinsetByInjAux_spec {α : Type*} [DecidableEq α] {f : α → ℚ} :
    ∀ (n : ℕ) (S : Finset α) (hcard : S.card = n) (_ : Set.InjOn f S),
      let l := sortFinsetByInjAux f n S hcard
      l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ List.Pairwise (fun x y ↦ f x < f y) l := by
  intro n
  induction n with
  | zero =>
    intro S hcard _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    simp [sortFinsetByInjAux]
  | succ k ih =>
    intro S hcard hinj
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℚ := (S.image f).min' (hne.image f)
    have hex : ∃ x ∈ S, f x = m := Finset.mem_image.mp (Finset.min'_mem (S.image f) (hne.image f))
    let x₀ : α := Classical.choose hex
    have hx₀_spec := Classical.choose_spec hex
    have hx₀S : x₀ ∈ S := hx₀_spec.1
    have hfx₀ : f x₀ = m := hx₀_spec.2
    have hcard' : (S.erase x₀).card = k := by
      have := Finset.card_erase_add_one hx₀S
      omega
    have hinj' : Set.InjOn f (S.erase x₀) :=
      hinj.mono (Finset.erase_subset x₀ S)
    obtain ⟨hnodup, hmem, hpair⟩ := ih (S.erase x₀) hcard' hinj'
    let rest := sortFinsetByInjAux f k (S.erase x₀) hcard'
    have hdef : sortFinsetByInjAux f (k + 1) S hcard = x₀ :: rest := rfl
    change (sortFinsetByInjAux f (k + 1) S hcard).Nodup ∧
      (∀ x, x ∈ sortFinsetByInjAux f (k + 1) S hcard ↔ x ∈ S) ∧
      List.Pairwise (fun x y ↦ f x < f y) (sortFinsetByInjAux f (k + 1) S hcard)
    rw [hdef]
    refine ⟨List.nodup_cons.mpr ⟨fun h ↦ Finset.notMem_erase x₀ S ((hmem x₀).mp h), hnodup⟩,
      fun x ↦ ?_, List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hpair⟩⟩
    · rw [List.mem_cons, hmem, Finset.mem_erase]
      by_cases hxx : x = x₀
      · subst hxx
        simp [hx₀S]
      · simp [hxx]
    · have hy_er : y ∈ S.erase x₀ := (hmem y).mp hy
      have hyS : y ∈ S := Finset.mem_of_mem_erase hy_er
      have hy_ne : y ≠ x₀ := Finset.ne_of_mem_erase hy_er
      have hle : f x₀ ≤ f y := by
        rw [hfx₀]
        exact Finset.min'_le (S.image f) (f y) (Finset.mem_image_of_mem f hyS)
      have hne_f : f x₀ ≠ f y := fun hfeq ↦ hy_ne (hinj hx₀S hyS hfeq).symm
      exact lt_of_le_of_ne hle hne_f

/-- Canonical sequence of operations in `H` ordered by `L.pt` (`prelim.tex:80-83`). -/
noncomputable def PointLinearization.seqOps {H : History Id P M Arg Ret}
    (L : PointLinearization H) : List (Operation Id P M Arg Ret) := by
  classical
  exact sortFinsetByInjAux L.pt H.card H rfl

/-- Specification of `PointLinearization.seqOps`: duplicate-free, equal to `H` as a set, and
strictly sorted by `L.pt`. -/
theorem PointLinearization.seqOps_spec {H : History Id P M Arg Ret} (L : PointLinearization H) :
    L.seqOps.Nodup ∧ (∀ o, o ∈ L.seqOps ↔ o ∈ H) ∧
      List.Pairwise (fun o₁ o₂ ↦ L.pt o₁ < L.pt o₂) L.seqOps := by
  classical
  exact sortFinsetByInjAux_spec H.card H rfl L.injOn

/-- Induced sequential trace `tr_<` of a `PointLinearization` (`prelim.tex:81-83`). -/
@[expose]
noncomputable def PointLinearization.trace {H : History Id P M Arg Ret}
    (L : PointLinearization H) : List (AbstractOp M Arg Ret) :=
  L.seqOps.map Operation.abs

/-- Every `PointLinearization` unconditionally induces an `OrderLinearization` with identical
operation sequence and abstract trace. -/
noncomputable def PointLinearization.toOrderLinearization {H : History Id P M Arg Ret}
    (L : PointLinearization H) : OrderLinearization H where
  ops := L.seqOps
  nodup := L.seqOps_spec.1
  mem_iff := L.seqOps_spec.2.1
  pairwise_not_hb := by
    refine L.seqOps_spec.2.2.imp_of_mem fun {o₁ o₂} ho₁ ho₂ hlt hhb ↦ ?_
    rw [happensBefore_iff] at hhb
    have h₁ := L.inv_lt o₁ (L.seqOps_spec.2.1 _ |>.mp ho₁)
    have h₂ := L.lt_res o₂ (L.seqOps_spec.2.1 _ |>.mp ho₂)
    linarith

@[simp]
theorem PointLinearization.toOrderLinearization_trace {H : History Id P M Arg Ret}
    (L : PointLinearization H) : L.toOrderLinearization.trace = L.trace := by
  simp [PointLinearization.toOrderLinearization, PointLinearization.trace, OrderLinearization.trace]

private theorem list_eq_of_perm_of_pairwise_lt {α : Type*} (f : α → ℚ) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
      List.Pairwise (fun x y ↦ f x < f y) l₁ →
      List.Pairwise (fun x y ↦ f x < f y) l₂ → l₁ = l₂
  | [], _, hp, _, _ => hp.nil_eq
  | a :: _, [], hp, _, _ => absurd hp.symm.nil_eq (by simp)
  | a :: t₁, b :: t₂, hp, hp₁, hp₂ => by
    obtain ⟨ha₁, ht₁⟩ := List.pairwise_cons.mp hp₁
    obtain ⟨hb₂, ht₂⟩ := List.pairwise_cons.mp hp₂
    have hab : a = b := by
      have ha_in : a ∈ b :: t₂ := hp.subset List.mem_cons_self
      have hb_in : b ∈ a :: t₁ := hp.symm.subset List.mem_cons_self
      rcases List.mem_cons.mp ha_in with rfl | ha_t₂
      · rfl
      · rcases List.mem_cons.mp hb_in with hba | hb_t₁
        · exact hba.symm
        · exfalso
          have h1 := hb₂ a ha_t₂
          have h2 := ha₁ b hb_t₁
          linarith
    subst hab
    exact congrArg (a :: ·)
      (list_eq_of_perm_of_pairwise_lt f (List.Perm.cons_inv hp) ht₁ ht₂)

/-- Constructive open-interval point assignment for any `<_H`-compatible operation list without
cross-process endpoint ties. -/
private theorem exists_open_points_of_pairwise :
    ∀ (ops : List (Operation Id P M Arg Ret)),
      ops.Nodup →
      List.Pairwise (fun o₁ o₂ ↦ ¬ happensBefore o₂ o₁) ops →
      (∀ o₁ ∈ ops, ∀ o₂ ∈ ops, o₁.res ≠ o₂.inv) →
      ∀ (low : ℚ), (∀ o ∈ ops, low < o.res) →
        ∃ pt : Operation Id P M Arg Ret → ℚ,
          (∀ o ∈ ops, max low o.inv < pt o ∧ pt o < o.res) ∧
          List.Pairwise (fun o₁ o₂ ↦ pt o₁ < pt o₂) ops := by
  classical
  intro ops
  induction ops with
  | nil =>
    intro _ _ _ _ _
    exact ⟨fun o ↦ (o.inv + o.res) / 2, by simp, List.Pairwise.nil⟩
  | cons a rest ih =>
    intro hnodup hpair hnotie low hlow
    obtain ⟨ha_notMem, hnodup_rest⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hpair_head, hpair_rest⟩ := List.pairwise_cons.mp hpair
    have hU_exists : ∃ U : ℚ, U ≤ a.res ∧ (∀ y ∈ rest, U ≤ y.res) ∧ max low a.inv < U := by
      have hlist_all : ∀ l : List (Operation Id P M Arg Ret),
          (∀ y ∈ l, max low a.inv < y.res) →
          ∃ U : ℚ, U ≤ a.res ∧ (∀ y ∈ l, U ≤ y.res) ∧ max low a.inv < U := by
        intro l
        induction l with
        | nil =>
          intro _
          refine ⟨a.res, le_rfl, by simp, ?_⟩
          exact max_lt (hlow a List.mem_cons_self) a.inv_lt_res
        | cons y tl ihl =>
          intro hall
          obtain ⟨U₀, hU₀_a, hU₀_tl, hU₀_gt⟩ :=
            ihl (fun z hz ↦ hall z (List.mem_cons_of_mem _ hz))
          refine ⟨min U₀ y.res, (min_le_left _ _).trans hU₀_a, ?_,
            lt_min hU₀_gt (hall y List.mem_cons_self)⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hztl
          · exact min_le_right _ _
          · exact (min_le_left _ _).trans (hU₀_tl z hztl)
      refine hlist_all rest fun y hy ↦ max_lt (hlow y (List.mem_cons_of_mem _ hy)) ?_
      have hnot_hb : ¬ y.res < a.inv := by
        have := hpair_head y hy
        rwa [happensBefore_iff] at this
      have hne_tie : y.res ≠ a.inv :=
        hnotie y (List.mem_cons_of_mem _ hy) a List.mem_cons_self
      exact lt_of_le_of_ne (le_of_not_gt hnot_hb) hne_tie.symm
    obtain ⟨U, hU_a, hU_rest, hmax_lt_U⟩ := hU_exists
    let pt_a : ℚ := (max low a.inv + U) / 2
    have hpt_a_def : pt_a = (max low a.inv + U) / 2 := rfl
    have hpt_a_gt : max low a.inv < pt_a := by linarith
    have hpt_a_lt_U : pt_a < U := by linarith
    have hpt_a_lt_res : ∀ y ∈ rest, pt_a < y.res :=
      fun y hy ↦ lt_of_lt_of_le hpt_a_lt_U (hU_rest y hy)
    obtain ⟨pt₀, hpt₀_bounds, hpt₀_pair⟩ := ih hnodup_rest hpair_rest
      (fun x hx y hy ↦ hnotie x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      pt_a hpt_a_lt_res
    let pt (x : Operation Id P M Arg Ret) : ℚ := if x = a then pt_a else pt₀ x
    refine ⟨pt, fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ?_⟩⟩
    · rcases List.mem_cons.mp hx with rfl | hx_rest
      · simp only [pt, ↓reduceIte]
        exact ⟨hpt_a_gt, lt_of_lt_of_le hpt_a_lt_U hU_a⟩
      · have hne : x ≠ a := fun h ↦ ha_notMem (h ▸ hx_rest)
        simp only [pt, hne, ↓reduceIte]
        obtain ⟨hgt, hlt⟩ := hpt₀_bounds x hx_rest
        refine ⟨?_, hlt⟩
        have hlow_le : low < pt_a := (le_max_left low a.inv).trans_lt hpt_a_gt
        exact max_lt (hlow_le.trans ((le_max_left pt_a x.inv).trans_lt hgt))
          ((le_max_right pt_a x.inv).trans_lt hgt)
    · have hne : y ≠ a := fun h ↦ ha_notMem (h ▸ hy)
      simp only [pt, ↓reduceIte, hne]
      exact (le_max_left pt_a y.inv).trans_lt (hpt₀_bounds y hy).1
    · refine hpt₀_pair.imp_of_mem fun {x y} hx hy hlt ↦ ?_
      have hxa : x ≠ a := fun h ↦ ha_notMem (h ▸ hx)
      have hya : y ≠ a := fun h ↦ ha_notMem (h ▸ hy)
      simpa [pt, hxa, hya] using hlt

/-- Under `History.NoEndpointTie`, every `OrderLinearization` of `H` is realized by a strict
open-interval `PointLinearization` with the exact same sequential operation order and trace. -/
theorem OrderLinearization.exists_pointLinearization {H : History Id P M Arg Ret}
    (hnotie : H.NoEndpointTie) (L : OrderLinearization H) :
    ∃ P_lin : PointLinearization H, P_lin.seqOps = L.ops ∧ P_lin.trace = L.trace := by
  have hlow_exists : ∃ low : ℚ, ∀ o ∈ L.ops, low < o.inv := by
    induction L.ops with
    | nil => exact ⟨0, by simp⟩
    | cons a tl ih =>
      obtain ⟨low₀, hlow₀⟩ := ih
      refine ⟨min low₀ (a.inv - 1), fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · exact lt_of_le_of_lt (min_le_left _ _) (hlow₀ x hxtl)
  obtain ⟨low, hlow_inv⟩ := hlow_exists
  obtain ⟨pt, hbounds, hpair_lt⟩ := exists_open_points_of_pairwise L.ops L.nodup L.pairwise_not_hb
    (fun o₁ ho₁ o₂ ho₂ ↦ hnotie o₁ ((L.mem_iff o₁).mp ho₁) o₂ ((L.mem_iff o₂).mp ho₂))
    low (fun o ho ↦ (hlow_inv o ho).trans o.inv_lt_res)
  have hinj : Set.InjOn pt H := by
    intro x hx y hy hpt_eq
    have hx_ops : x ∈ L.ops := (L.mem_iff x).mpr hx
    have hy_ops : y ∈ L.ops := (L.mem_iff y).mpr hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx_ops
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy_ops
    rcases lt_trichotomy i j with hij | rfl | hji
    · exfalso
      have := (List.pairwise_iff_getElem.mp hpair_lt) i j hi hj hij
      linarith
    · rfl
    · exfalso
      have := (List.pairwise_iff_getElem.mp hpair_lt) j i hj hi hji
      linarith
  let P_lin : PointLinearization H :=
    { pt := pt
      injOn := hinj
      inv_lt := fun o ho ↦ (le_max_right low o.inv).trans_lt (hbounds o ((L.mem_iff o).mpr ho)).1
      lt_res := fun o ho ↦ (hbounds o ((L.mem_iff o).mpr ho)).2 }
  have hperm : P_lin.seqOps.Perm L.ops := by
    rw [List.perm_ext_iff_of_nodup P_lin.seqOps_spec.1 L.nodup]
    intro o
    rw [P_lin.seqOps_spec.2.1, L.mem_iff]
  have hseq_eq : P_lin.seqOps = L.ops :=
    list_eq_of_perm_of_pairwise_lt P_lin.pt hperm P_lin.seqOps_spec.2.2 hpair_lt
  exact ⟨P_lin, hseq_eq, congrArg (List.map Operation.abs) hseq_eq⟩

/-- Strict open-interval point-linearizability of `H` against specification language `S`
(`prelim.tex:79-85`). -/
@[expose]
def IsPointLinearizable (S : Language (AbstractOp M Arg Ret))
    (H : History Id P M Arg Ret) : Prop :=
  ∃ L : PointLinearization H, L.trace ∈ S

/-- Order-linearizability of `H` against specification language `S`: existence of a `<_H`-linear
extension whose abstract trace belongs to `S`. -/
@[expose]
def IsOrderLinearizable (S : Language (AbstractOp M Arg Ret))
    (H : History Id P M Arg Ret) : Prop :=
  ∃ L : OrderLinearization H, L.trace ∈ S

/-- Point-linearizability unconditionally implies order-linearizability. -/
theorem IsPointLinearizable.isOrderLinearizable {S : Language (AbstractOp M Arg Ret)}
    {H : History Id P M Arg Ret} (h : IsPointLinearizable S H) :
    IsOrderLinearizable S H := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L.toOrderLinearization, by simpa using hL⟩

/-- Under `History.NoEndpointTie`, point-linearizability and order-linearizability coincide. -/
theorem isPointLinearizable_iff_isOrderLinearizable {S : Language (AbstractOp M Arg Ret)}
    {H : History Id P M Arg Ret} (hnotie : H.NoEndpointTie) :
    IsPointLinearizable S H ↔ IsOrderLinearizable S H := by
  constructor
  · exact IsPointLinearizable.isOrderLinearizable
  · rintro ⟨L, hL⟩
    obtain ⟨P_lin, _, htr⟩ := L.exists_pointLinearization hnotie
    exact ⟨P_lin, htr.symm ▸ hL⟩

end SpecificationsAndLinearizability

section FrontierGraph

variable {Id P M Arg Ret : Type*}

/-- Finset of all order ideals of `(H, <_H)` (`lang-reachability.tex:29`). -/
@[expose]
noncomputable def historyIdeals (H : History Id P M Arg Ret) :
    Finset (Finset (Operation Id P M Arg Ret)) :=
  idealsFinset happensBefore H

/-- Membership in `historyIdeals H`. -/
theorem mem_historyIdeals_iff {H : History Id P M Arg Ret}
    {I : Finset (Operation Id P M Arg Ret)} :
    I ∈ historyIdeals H ↔ IsFinsetIdeal happensBefore H I :=
  mem_idealsFinset

/-- Frontier `max_{<_H}(I)` of an ideal `I ⊆ H` (`lang-reachability.tex:38`). -/
@[expose]
noncomputable def historyFrontier (I : Finset (Operation Id P M Arg Ret)) :
    Finset (Operation Id P M Arg Ret) :=
  frontierOf happensBefore I

/-- Ideals of `(H, <_H)` are uniquely determined by their frontiers
(`lang-reachability.tex:48-55`). -/
theorem historyIdeal_eq_of_frontier_eq {H I₁ I₂ : Finset (Operation Id P M Arg Ret)}
    (hI₁ : IsFinsetIdeal happensBefore H I₁) (hI₂ : IsFinsetIdeal happensBefore H I₂)
    (hf : historyFrontier I₁ = historyFrontier I₂) : I₁ = I₂ :=
  ideal_eq_of_frontierOf_eq
    (fun o _ ↦ happensBefore_irrefl o)
    (fun _ _ _ _ _ _ ↦ happensBefore_trans)
    hI₁ hI₂ hf

/-- Frontier graph `G_H = (N_H, E_H)` of a history `H` (`lang-reachability.tex:29-31`). -/
noncomputable def frontierGraph (H : History Id P M Arg Ret) :
    FinLabeledDigraph (Finset (Operation Id P M Arg Ret)) (AbstractOp M Arg Ret) := by
  classical
  refine
    { nodes := historyIdeals H
      edges := (idealEdges happensBefore H).image fun e ↦ (e.1, e.2.1.abs, e.2.2)
      source_mem := ?_
      target_mem := ?_ }
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    exact mem_idealsFinset.mpr (mem_idealEdges.mp he₀).1
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    exact mem_idealsFinset.mpr (mem_idealEdges.mp he₀).2.1

@[simp]
theorem frontierGraph_nodes (H : History Id P M Arg Ret) :
    (frontierGraph H).nodes = historyIdeals H := by
  simp [frontierGraph]

/-- Membership in `(frontierGraph H).nodes`. -/
theorem mem_frontierGraph_nodes {H : History Id P M Arg Ret}
    {I : Finset (Operation Id P M Arg Ret)} :
    I ∈ (frontierGraph H).nodes ↔ IsFinsetIdeal happensBefore H I := by
  simp [frontierGraph, historyIdeals]

/-- Membership in `(frontierGraph H).edges`. -/
theorem mem_frontierGraph_edges {H : History Id P M Arg Ret}
    {I₁ I₂ : Finset (Operation Id P M Arg Ret)} {a : AbstractOp M Arg Ret} :
    (I₁, a, I₂) ∈ (frontierGraph H).edges ↔
      ∃ o : Operation Id P M Arg Ret,
        (I₁, o, I₂) ∈ idealEdges happensBefore H ∧ o.abs = a := by
  classical
  simp only [frontierGraph, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨J₁, o, J₂⟩, he, h1, h2, h3⟩
    subst h1 h2 h3
    exact ⟨o, he, rfl⟩
  · rintro ⟨o, he, rfl⟩
    exact ⟨(I₁, o, I₂), he, rfl, rfl, rfl⟩

private def walkCastTarget {V α : Type*} {G : FinLabeledDigraph V α} {s t₁ t₂ : V}
    (h : t₁ = t₂) (π : G.Walk s t₁) : G.Walk s t₂ :=
  h ▸ π

private theorem walkCastTarget_label {V α : Type*} {G : FinLabeledDigraph V α} {s t₁ t₂ : V}
    (h : t₁ = t₂) (π : G.Walk s t₁) : (walkCastTarget h π).label = π.label := by
  subst h
  rfl

/-- Every walk `π : (frontierGraph H).Walk I₁ I₂` corresponds to a duplicate-free list of added
operations `ops` disjoint from `I₁` such that `I₂ = I₁ ∪ ops.toFinset`, `π.label = ops.map abs`,
and `ops` is compatible with `happensBefore`. -/
theorem frontierWalk_to_ops {H : History Id P M Arg Ret}
    {I₁ I₂ : Finset (Operation Id P M Arg Ret)}
    (π : (frontierGraph H).Walk I₁ I₂) :
    I₁ ⊆ I₂ ∧
      ∃ ops : List (Operation Id P M Arg Ret),
        ops.Nodup ∧
        (∀ o, o ∈ I₂ ↔ o ∈ I₁ ∨ o ∈ ops) ∧
        (∀ o ∈ ops, o ∉ I₁) ∧
        List.Pairwise (fun x y ↦ ¬ happensBefore y x) ops ∧
        π.label = ops.map Operation.abs := by
  induction π with
  | nil _ =>
    exact ⟨Finset.Subset.refl _, [], List.nodup_nil, by simp, by simp, List.Pairwise.nil, rfl⟩
  | @cons U V W a he rest ih =>
    obtain ⟨o, heo, rfl⟩ := mem_frontierGraph_edges.mp he
    obtain ⟨hU_id, hV_id, hoU, hV_mem⟩ := mem_idealEdges.mp heo
    dsimp only at hU_id hV_id hoU hV_mem
    obtain ⟨hVW, ops, hnodup, hW_mem, hops_disj, hpair, hlbl⟩ := ih
    have hUV : U ⊆ V := fun z hz ↦ (hV_mem z).mpr (Or.inr hz)
    have ho_not_ops : o ∉ ops := fun ho_in ↦ hops_disj o ho_in ((hV_mem o).mpr (Or.inl rfl))
    refine ⟨hUV.trans hVW, o :: ops, List.nodup_cons.mpr ⟨ho_not_ops, hnodup⟩,
      fun z ↦ ?_, fun z hz ↦ ?_, List.pairwise_cons.mpr ⟨fun y hy hhb ↦ ?_, hpair⟩, ?_⟩
    · rw [hW_mem z, hV_mem z, List.mem_cons]
      tauto
    · rcases List.mem_cons.mp hz with rfl | hz_ops
      · exact hoU
      · intro hzU
        exact hops_disj z hz_ops (hUV hzU)
    · have hyW : y ∈ W := (hW_mem y).mpr (Or.inr hy)
      have hW_id : IsFinsetIdeal happensBefore H W :=
        mem_frontierGraph_nodes.mp rest.target_mem
      have hyH : y ∈ H := (isFinsetIdeal_iff.mp hW_id).1 hyW
      have hoV : o ∈ V := (hV_mem o).mpr (Or.inl rfl)
      have hyV : y ∈ V := (isFinsetIdeal_iff.mp hV_id).2 y hyH o hoV hhb
      exact hops_disj y hy hyV
    · simp [hlbl]

/-- Every `<_H`-compatible list of operations `ops` disjoint from an ideal `I₁` with `ops ⊆ H`
induces a walk in `frontierGraph H` from `I₁` to `I₁ ∪ ops.toFinset` labeled `ops.map abs`. -/
theorem ops_to_frontierWalk [DecidableEq (Operation Id P M Arg Ret)]
    {H : History Id P M Arg Ret} :
    ∀ (ops : List (Operation Id P M Arg Ret)) (I₁ : Finset (Operation Id P M Arg Ret)),
      IsFinsetIdeal happensBefore H I₁ →
      ops.Nodup →
      (∀ o ∈ ops, o ∈ H ∧ o ∉ I₁) →
      (∀ x ∈ H, ∀ y ∈ ops, happensBefore x y → x ∈ I₁ ∨ x ∈ ops) →
      List.Pairwise (fun x y ↦ ¬ happensBefore y x) ops →
      ∃ π : (frontierGraph H).Walk I₁ (I₁ ∪ ops.toFinset),
        π.label = ops.map Operation.abs := by
  intro ops
  induction ops with
  | nil =>
    intro I₁ hI₁ _ _ _ _
    have hunion : I₁ ∪ ([] : List (Operation Id P M Arg Ret)).toFinset = I₁ := by simp
    exact ⟨walkCastTarget hunion.symm (.nil (mem_frontierGraph_nodes.mpr hI₁)),
      walkCastTarget_label _ _⟩
  | cons o rest ih =>
    intro I₁ hI₁ hnodup hops_in hdown hpair
    obtain ⟨ho_not_rest, hnodup_rest⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hpair_head, hpair_rest⟩ := List.pairwise_cons.mp hpair
    obtain ⟨hoH, hoI₁⟩ := hops_in o List.mem_cons_self
    obtain ⟨hI₁_sub, hI₁_down⟩ := isFinsetIdeal_iff.mp hI₁
    let I₂ : Finset (Operation Id P M Arg Ret) := insert o I₁
    have hI₂ : IsFinsetIdeal happensBefore H I₂ := by
      rw [isFinsetIdeal_iff]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hoH, hI₁_sub⟩, fun x hx y hy hxy ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with hyo | hyI₁
      · rw [hyo] at hxy
        rcases hdown x hx o List.mem_cons_self hxy with hxI₁ | hx_cons
        · exact Finset.mem_insert_of_mem hxI₁
        · rcases List.mem_cons.mp hx_cons with hxo | hx_rest
          · rw [hxo] at hxy
            exact False.elim (happensBefore_irrefl _ hxy)
          · exact False.elim (hpair_head x hx_rest hxy)
      · exact Finset.mem_insert_of_mem (hI₁_down x hx y hyI₁ hxy)
    have he_ideal : (I₁, o, I₂) ∈ idealEdges happensBefore H := by
      rw [mem_idealEdges]
      exact ⟨hI₁, hI₂, hoI₁, fun z ↦ Finset.mem_insert⟩
    have he_fg : (I₁, o.abs, I₂) ∈ (frontierGraph H).edges :=
      mem_frontierGraph_edges.mpr ⟨o, he_ideal, rfl⟩
    obtain ⟨π_rest, hlbl_rest⟩ := ih I₂ hI₂ hnodup_rest
      (fun y hy ↦ ⟨(hops_in y (List.mem_cons_of_mem _ hy)).1, fun hyI₂ ↦ by
        rcases Finset.mem_insert.mp hyI₂ with hyo | hyI₁
        · rw [hyo] at hy
          exact ho_not_rest hy
        · exact (hops_in y (List.mem_cons_of_mem _ hy)).2 hyI₁⟩)
      (fun x hx y hy hxy ↦ by
        rcases hdown x hx y (List.mem_cons_of_mem _ hy) hxy with hxI₁ | hx_cons
        · exact Or.inl (Finset.mem_insert_of_mem hxI₁)
        · rcases List.mem_cons.mp hx_cons with hxo | hx_rest
          · rw [hxo]
            exact Or.inl (Finset.mem_insert_self o I₁)
          · exact Or.inr hx_rest)
      hpair_rest
    have hunion : I₂ ∪ rest.toFinset = I₁ ∪ (o :: rest).toFinset := by
      ext z
      simp only [I₂, Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
      tauto
    refine ⟨walkCastTarget hunion (FinLabeledDigraph.Walk.cons he_fg π_rest), ?_⟩
    rw [walkCastTarget_label, FinLabeledDigraph.Walk.label_cons, hlbl_rest, List.map_cons]

/-- `frontierGraph H` is a graded permutation-consistent DAG from `∅` with `grade := Finset.card`
(`oodt-algo.tex:30-43`). -/
theorem isGradedPermDAG_frontierGraph (H : History Id P M Arg Ret) :
    IsGradedPermDAG (frontierGraph H) Finset.card ∅ := by
  classical
  refine
    { source_mem := mem_frontierGraph_nodes.mpr (isFinsetIdeal_empty happensBefore H)
      grade_source := Finset.card_empty
      grade_edge := ?_
      walk_perm := ?_ }
  · rintro ⟨I₁, a, I₂⟩ he
    obtain ⟨o, heo, _⟩ := mem_frontierGraph_edges.mp he
    obtain ⟨_, _, hoU, hmem⟩ := mem_idealEdges.mp heo
    dsimp only at hoU hmem ⊢
    have hV : I₂ = insert o I₁ := by
      ext z
      rw [Finset.mem_insert]
      exact hmem z
    rw [hV, Finset.card_insert_of_notMem hoU]
  · intro I π₁ π₂
    obtain ⟨_, ops₁, hnodup₁, hmem₁, _, _, hlbl₁⟩ := frontierWalk_to_ops π₁
    obtain ⟨_, ops₂, hnodup₂, hmem₂, _, _, hlbl₂⟩ := frontierWalk_to_ops π₂
    have hperm_ops : ops₁.Perm ops₂ := by
      rw [List.perm_ext_iff_of_nodup hnodup₁ hnodup₂]
      intro o
      have h1 := hmem₁ o
      have h2 := hmem₂ o
      simp only [Finset.notMem_empty, false_or] at h1 h2
      exact h1.symm.trans h2
    rw [hlbl₁, hlbl₂]
    exact hperm_ops.map Operation.abs

/-- **Proposition 3.1 (Order-linearization correspondence, unconditional)**
(`lang-reachability.tex:75-84`): a word `w` over `AbstractOp M Arg Ret` is the trace of an
`OrderLinearization` of `H` iff there exists an `(∅, H)`-walk `π` in `frontierGraph H` with
`π.label = w`. -/
theorem prop_3_1_order_walk_correspondence (H : History Id P M Arg Ret)
    (w : List (AbstractOp M Arg Ret)) :
    (∃ L : OrderLinearization H, L.trace = w) ↔
      ∃ π : (frontierGraph H).Walk ∅ H, π.label = w := by
  classical
  constructor
  · rintro ⟨L, rfl⟩
    obtain ⟨π, hlbl⟩ := ops_to_frontierWalk (H := H) L.ops ∅
      (isFinsetIdeal_empty happensBefore H) L.nodup
      (fun o ho ↦ ⟨(L.mem_iff o).mp ho, Finset.notMem_empty o⟩)
      (fun x hx _ _ _ ↦ Or.inr ((L.mem_iff x).mpr hx))
      L.pairwise_not_hb
    have hunion : (∅ : Finset (Operation Id P M Arg Ret)) ∪ L.ops.toFinset = H := by
      ext o
      simp [L.mem_iff]
    refine ⟨walkCastTarget hunion π, ?_⟩
    rw [walkCastTarget_label, hlbl]
    rfl
  · rintro ⟨π, rfl⟩
    obtain ⟨_, ops, hnodup, hmem, _, hpair, hlbl⟩ := frontierWalk_to_ops π
    refine ⟨{ ops := ops
              nodup := hnodup
              mem_iff := fun o ↦ by simpa using (hmem o).symm
              pairwise_not_hb := hpair }, hlbl.symm⟩

/-- Forward direction of **Proposition 3.1** (unconditional): every strict open-interval
`PointLinearization` of `H` induces an `(∅, H)`-walk in `frontierGraph H` with identical trace. -/
theorem exists_frontierWalk_of_pointLinearization {H : History Id P M Arg Ret}
    (L : PointLinearization H) :
    ∃ π : (frontierGraph H).Walk ∅ H, π.label = L.trace :=
  (prop_3_1_order_walk_correspondence H L.trace).mp
    ⟨L.toOrderLinearization, L.toOrderLinearization_trace⟩

/-- **Proposition 3.1 (Point-linearization correspondence)** (`lang-reachability.tex:75-84`):
under `History.NoEndpointTie`, a word `w` is the sequential trace of a strict open-interval
`PointLinearization` of `H` iff there exists an `(∅, H)`-walk `π` in `frontierGraph H` with
`π.label = w`. -/
theorem prop_3_1_point_walk_correspondence {H : History Id P M Arg Ret}
    (hnotie : H.NoEndpointTie) (w : List (AbstractOp M Arg Ret)) :
    (∃ L : PointLinearization H, L.trace = w) ↔
      ∃ π : (frontierGraph H).Walk ∅ H, π.label = w := by
  rw [← prop_3_1_order_walk_correspondence]
  constructor
  · rintro ⟨L, rfl⟩
    exact ⟨L.toOrderLinearization, L.toOrderLinearization_trace⟩
  · rintro ⟨L, rfl⟩
    obtain ⟨P_lin, _, htr⟩ := L.exists_pointLinearization hnotie
    exact ⟨P_lin, htr⟩

/-- **Corollary 3.2 (Order-linearizability as language reachability, unconditional)**
(`lang-reachability.tex:92-97`): `H` is order-linearizable against `S` iff `H` is `S`-reachable
from `∅` in `frontierGraph H`. -/
theorem cor_3_2_orderLinearizable_iff_languageReachable
    (S : Language (AbstractOp M Arg Ret)) (H : History Id P M Arg Ret) :
    IsOrderLinearizable S H ↔ LanguageReachable (frontierGraph H) S ∅ H := by
  rw [languageReachable_iff]
  constructor
  · rintro ⟨L, hL⟩
    obtain ⟨π, hlbl⟩ := (prop_3_1_order_walk_correspondence H L.trace).mp ⟨L, rfl⟩
    exact ⟨π, hlbl.symm ▸ hL⟩
  · rintro ⟨π, hπ⟩
    obtain ⟨L, hlbl⟩ := (prop_3_1_order_walk_correspondence H π.label).mpr ⟨π, rfl⟩
    exact ⟨L, hlbl.symm ▸ hπ⟩

/-- **Corollary 3.2 (Point-linearizability as language reachability)**
(`lang-reachability.tex:92-97`): under `History.NoEndpointTie`, `H` is point-linearizable against
`S` iff `H` is `S`-reachable from `∅` in `frontierGraph H`. -/
theorem cor_3_2_pointLinearizable_iff_languageReachable
    {S : Language (AbstractOp M Arg Ret)} {H : History Id P M Arg Ret}
    (hnotie : H.NoEndpointTie) :
    IsPointLinearizable S H ↔ LanguageReachable (frontierGraph H) S ∅ H := by
  rw [isPointLinearizable_iff_isOrderLinearizable hnotie,
    cor_3_2_orderLinearizable_iff_languageReachable]

theorem card_frontierGraph_edges_le (H : History Id P M Arg Ret) :
    (frontierGraph H).edges.card ≤ (idealEdges happensBefore H).card := by
  classical
  exact Finset.card_image_le

/-- **Lemma 3.3 (Frontier graph size bound)** (`lang-reachability.tex:105-110`): for any
well-formed history `H` with `n = H.card` operations and `k = H.procs.card` processes,
`|(frontierGraph H).nodes| ≤ 1 + n * 2 ^ (k - 1)` and
`|(frontierGraph H).edges| ≤ n * k * 2 ^ (k - 1)`. -/
theorem lem_3_3_frontierGraph_size [DecidableEq P] {H : History Id P M Arg Ret}
    (hH : H.WellFormed) :
    (frontierGraph H).nodes.card ≤ 1 + H.card * 2 ^ (H.procs.card - 1) ∧
      (frontierGraph H).edges.card ≤ H.card * H.procs.card * 2 ^ (H.procs.card - 1) := by
  refine ⟨card_idealsFinset_le hH.isChainDisjoint, ?_⟩
  exact (card_frontierGraph_edges_le H).trans (card_idealEdges_le hH.isChainDisjoint)

end FrontierGraph

section BoundaryCounterexamples

/-- Concrete witness for the cross-process endpoint-tie boundary (`prelim.tex:68, 79` vs.
`lang-reachability.tex:75-97`): a well-formed 2-process history `H` with positive rational
timestamps (`o₂` on process `0` over `[1, 2]`, `o₁` on process `1` over `[2, 3]`) and a
sequential ADT specification `D` such that `H` is `D.seqSpec`-reachable in `frontierGraph H`
(and order-linearizable), yet admits no strict open-interval `PointLinearization` in `D.seqSpec`. -/
theorem not_pointLinearizable_of_frontierReachable_endpoint_tie :
    ∃ (H : History ℕ (Fin 2) Bool Unit Unit) (D : ADTSpec (Fin 3) (AbstractOp Bool Unit Unit)),
      H.WellFormed ∧ H.HasPositiveTimes ∧ IsPrefixClosed D.seqSpec ∧
        LanguageReachable (frontierGraph H) D.seqSpec ∅ H ∧ ¬ IsPointLinearizable D.seqSpec H := by
  let o₂ : Operation ℕ (Fin 2) Bool Unit Unit :=
    ⟨0, 0, false, (), (), 1, 2, by norm_num⟩
  let o₁ : Operation ℕ (Fin 2) Bool Unit Unit :=
    ⟨1, 1, true, (), (), 2, 3, by norm_num⟩
  let H : History ℕ (Fin 2) Bool Unit Unit := {o₁, o₂}
  let D : ADTSpec (Fin 3) (AbstractOp Bool Unit Unit) :=
    { lts := { Tr := fun s a s' ↦
                 (s = 0 ∧ a = o₁.abs ∧ s' = 1) ∨ (s = 1 ∧ a = o₂.abs ∧ s' = 2) }
      init := 0 }
  refine ⟨H, D, ?_, ?_, D.isPrefixClosed_seqSpec, ?_, ?_⟩
  · refine ⟨fun a ha b hb hid ↦ ?_, fun a ha b hb hne hproc ↦ ?_⟩
    · simp only [H, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · simp [o₁, o₂] at hid
      · simp [o₁, o₂] at hid
      · rfl
    · simp only [H, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hne rfl)
      · exfalso
        exact Fin.zero_ne_one.symm hproc
      · exfalso
        exact Fin.zero_ne_one hproc
      · exact False.elim (hne rfl)
  · intro o ho
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl <;> norm_num [o₁, o₂]
  · rw [← cor_3_2_orderLinearizable_iff_languageReachable]
    have hne12 : o₁ ≠ o₂ := by
      intro h
      have := congrArg Operation.id h
      simp [o₁, o₂] at this
    refine ⟨{ ops := [o₁, o₂]
              nodup := by simp [hne12]
              mem_iff := fun o ↦ by simp [H]
              pairwise_not_hb := by norm_num [o₁, o₂] }, ?_⟩
    exact ⟨2, .stepL (Or.inl ⟨rfl, rfl, rfl⟩) (.stepL (Or.inr ⟨rfl, rfl, rfl⟩) .refl)⟩
  · rintro ⟨P_lin, s_end, hmtr⟩
    have ho₁H : o₁ ∈ H := by simp [H]
    have ho₂H : o₂ ∈ H := by simp [H]
    have hpt₂_lt_pt₁ : P_lin.pt o₂ < P_lin.pt o₁ := by
      have h2 := P_lin.lt_res o₂ ho₂H
      have h1 := P_lin.inv_lt o₁ ho₁H
      have heq2 : o₂.res = o₁.inv := rfl
      linarith
    have hlen : P_lin.seqOps.length = 2 := by
      have hne12 : o₁ ≠ o₂ := by
        intro h
        have := congrArg Operation.id h
        simp [o₁, o₂] at this
      have hcard : H.card = 2 := Finset.card_pair hne12
      exact P_lin.toOrderLinearization.length_ops.trans hcard
    rcases hseq : P_lin.seqOps with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
    · simp [hseq] at hlen
    · simp [hseq] at hlen
    · have htr_xy : P_lin.trace = [x.abs, y.abs] := by
        simp [PointLinearization.trace, hseq]
      rw [htr_xy] at hmtr
      cases hmtr with
      | stepL hstep₁ hmtr₁ =>
        rcases hstep₁ with ⟨_, hx_abs, rfl⟩ | ⟨h01, _, _⟩
        · cases hmtr₁ with
          | stepL hstep₂ _ =>
            rcases hstep₂ with ⟨h10, _, _⟩ | ⟨_, hy_abs, _⟩
            · exact absurd h10 (by decide)
            · have hxH : x ∈ H := (P_lin.seqOps_spec.2.1 x).mp (by simp [hseq])
              have hyH : y ∈ H := (P_lin.seqOps_spec.2.1 y).mp (by simp [hseq])
              have hx_eq : x = o₁ := by
                simp only [H, Finset.mem_insert, Finset.mem_singleton] at hxH
                rcases hxH with rfl | rfl
                · rfl
                · have := congrArg AbstractOp.method hx_abs
                  simp [Operation.abs, o₁, o₂] at this
              have hy_eq : y = o₂ := by
                simp only [H, Finset.mem_insert, Finset.mem_singleton] at hyH
                rcases hyH with rfl | rfl
                · have := congrArg AbstractOp.method hy_abs
                  simp [Operation.abs, o₁, o₂] at this
                · rfl
              subst hx_eq hy_eq
              have hpair := P_lin.seqOps_spec.2.2
              rw [hseq, List.pairwise_cons] at hpair
              have h12 : P_lin.pt o₁ < P_lin.pt o₂ := hpair.1 o₂ List.mem_cons_self
              linarith
        · exact absurd h01 (by decide)
    · simp [hseq] at hlen

/-- Concrete witness for the `0`-step walk boundary (`lang-reachability.tex:22` `n ≥ 1` vs.
`stack.tex:266`): the empty history `H = ∅` is point-linearizable against `{[]}` (and `0`-step
language-reachable in `frontierGraph ∅`), yet `frontierGraph ∅` admits no walk of length `≥ 1`. -/
theorem empty_history_no_positive_walk :
    let H : History ℕ ℕ Bool Unit Unit := ∅
    let L : Language (AbstractOp Bool Unit Unit) := {w | w = []}
    IsPointLinearizable L H ∧
      LanguageReachable (frontierGraph H) L ∅ H ∧
      ¬ ∃ π : (frontierGraph H).Walk ∅ H, 1 ≤ π.length := by
  intro H L
  have hlin : IsPointLinearizable L H := by
    let P_lin : PointLinearization H :=
      { pt := fun o ↦ (o.inv + o.res) / 2
        injOn := by simp [H]
        inv_lt := by simp [H]
        lt_res := by simp [H] }
    refine ⟨P_lin, ?_⟩
    have hlen : P_lin.seqOps.length = 0 := P_lin.toOrderLinearization.length_ops
    have hnil : P_lin.seqOps = [] := List.eq_nil_of_length_eq_zero hlen
    change P_lin.trace = []
    simp [PointLinearization.trace, hnil]
  have hnotie : H.NoEndpointTie := by simp [History.NoEndpointTie, H]
  refine ⟨hlin, (cor_3_2_pointLinearizable_iff_languageReachable hnotie).mp hlin, ?_⟩
  rintro ⟨π, hpos⟩
  cases π with
  | nil _ => simp at hpos
  | cons he _ =>
    obtain ⟨o, heo, _⟩ := mem_frontierGraph_edges.mp he
    obtain ⟨_, hI₂, _, hmem⟩ := mem_idealEdges.mp heo
    have hoH : o ∈ H := (isFinsetIdeal_iff.mp hI₂).1 ((hmem o).mpr (Or.inl rfl))
    simp [H] at hoH

end BoundaryCounterexamples

end Papers.arxiv_2509_05586
