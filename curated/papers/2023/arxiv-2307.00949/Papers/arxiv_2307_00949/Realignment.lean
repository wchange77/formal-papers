module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunther Bidlingmaier, "Greedy
   Minimum-Energy Scheduling", arXiv:2307.00949, https://arxiv.org/abs/2307.00949. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00949.RealignmentDefs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Papers.arxiv_2307_00949.RealignmentStep

/-!
# Algorithm 2 (`alg:real`), Realigned Schedule `S_real`, and Lemmas 7–10

This file formalizes Algorithm 2 (`alg:real`, `main.tex:519–559`) and the realignment analysis
theorems of Section 5 of Gunther Bidlingmaier, *Greedy Minimum-Energy Scheduling*
(`arXiv:2307.00949`, `main.tex:561–633, 855–998`):

- `fillWhile`, `fill` (recursing over all unclosed child valleys `V' ∈ childValleys V`, repairing
  the internal-only recursion at `main.tex:543`), `realignDown`, `realign`, and `realPattern`
  (`S_real`).
- **Lemma `lemma:invariant`** (`IsRealignStep`, `lemma_invariant`, `main.tex:562–582, 855–990`)
  at every reachable step of Algorithm 2 for all valleys `V` with `crit(V) ≥ 2`.
- **Lemma `lemma:s_real`** (`lemma_s_real`, `main.tex:584–586, 992–998`).
- **Lemma `lemma:phi_prop`** (`lemma_phi_prop`, `main.tex:588–602`).
- **Lemma `lemma:engagements`** (`lemma_engagements`, `main.tex:608–633`).
- Auxiliary busy-slot and monotonicity bounds (`busyCount_pltr_le_realPattern`,
  `busyCount_realPattern_le_two_mul`, `sum_busySlots_realPattern_le_two_mul`,
  `realPattern_eq_augPattern_of_not_closed`).

## References

* Gunther Bidlingmaier, *Greedy Minimum-Energy Scheduling*, `arXiv:2307.00949`.
-/

public section

namespace Papers.arxiv_2307_00949

/-! ### Algorithm 2 (`alg:real`, `main.tex:519–559`) -/

/-- Number of idle time slots on a single-processor busy pattern `b` (termination measure for
the `while`-loop of `fill`). -/
def idleCount {d : ℕ} (b : Fin (d + 1) → Bool) : ℕ :=
  (Finset.univ.filter fun t : Fin (d + 1) ↦ b t = false).card

/-- Predicate characterizing a low-density busy interval `B ⊆ V` on 1-indexed processor `k`
(`main.tex:534–535`). -/
def IsLowDensityBusy {J : Type*} [Fintype J] {I : Instance J} (C : CriticalSetFamily I)
    (st : RealignState I) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs)
    (V B : TimeInterval I.horizon) : Prop :=
  IsBusyInterval (st.busy ⟨k - 1, by omega⟩) B ∧
  B.toFinset ⊆ V.toFinset ∧
  C.critInterval B = C.critInterval V ∧
  I.peakDensity B.toFinset ≤ (k : ℝ) - 1

/-- Characterization of `IsLowDensityBusy`. -/
theorem isLowDensityBusy_iff {J : Type*} [Fintype J] {I : Instance J} {C : CriticalSetFamily I}
    {st : RealignState I} {k : ℕ} {hk1 : 1 ≤ k} {hkm : k ≤ I.numProcs}
    {V B : TimeInterval I.horizon} :
    IsLowDensityBusy C st k hk1 hkm V B ↔
      IsBusyInterval (st.busy ⟨k - 1, by omega⟩) B ∧
      B.toFinset ⊆ V.toFinset ∧
      C.critInterval B = C.critInterval V ∧
      I.peakDensity B.toFinset ≤ (k : ℝ) - 1 := by
  exact Iff.rfl

/-- The `while`-loop inside `fill(k, V)` (`main.tex:534–542`), terminating by strict decrease of
`idleCount` on processor `k`. Under `RealignInv`, Lemma `lemma:s_real` proves the loop never gets
stuck and exits only when no `IsLowDensityBusy` interval remains in `V`. -/
noncomputable def fillWhile {J : Type*} [Fintype J] {I : Instance J} (C : CriticalSetFamily I)
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs) (V : TimeInterval I.horizon)
    (st : RealignState I) : RealignState I := by
  classical
  let pk : Fin I.numProcs := ⟨k - 1, by omega⟩
  exact if hbad : ∃ B : TimeInterval I.horizon, IsLowDensityBusy C st k hk1 hkm V B then
    let B := Classical.choose hbad
    let c := C.critInterval V
    if hl : ∃ U : TimeInterval I.horizon, C.leftValley c B = some U ∧ 0 < st.sup U ∧
        idleCount ((closeValley st k hk1 hkm U).busy pk) < idleCount (st.busy pk) then
      fillWhile C k hk1 hkm V (closeValley st k hk1 hkm (Classical.choose hl))
    else if hr : ∃ U : TimeInterval I.horizon, C.rightValley c B = some U ∧ 0 < st.sup U ∧
        idleCount ((closeValley st k hk1 hkm U).busy pk) < idleCount (st.busy pk) then
      fillWhile C k hk1 hkm V (closeValley st k hk1 hkm (Classical.choose hr))
    else st
  else st
termination_by idleCount (st.busy ⟨k - 1, by omega⟩)
decreasing_by
  · exact (Classical.choose_spec hl).2.2
  · exact (Classical.choose_spec hr).2.2

/-- If no low-density busy interval exists in `V`, `fillWhile` returns `st` unchanged. -/
theorem fillWhile_eq_self_of_not_exists {J : Type*} [Fintype J] {I : Instance J}
    {C : CriticalSetFamily I} {k : ℕ} {hk1 : 1 ≤ k} {hkm : k ≤ I.numProcs}
    {V : TimeInterval I.horizon} {st : RealignState I}
    (hnone : ∀ B : TimeInterval I.horizon, ¬ IsLowDensityBusy C st k hk1 hkm V B) :
    fillWhile C k hk1 hkm V st = st := by
  rw [fillWhile.eq_1]
  exact dite_eq_right (fun ⟨B, hB⟩ ↦ hnone B hB)

/-- Fold a state transformer over a list of valleys. -/
def foldValleys {J : Type*} {I : Instance J}
    (f : TimeInterval I.horizon → RealignState I → RealignState I) :
    List (TimeInterval I.horizon) → RealignState I → RealignState I
  | [], st => st
  | V :: Vs, st => foldValleys f Vs (f V st)

/-- Recursive `fill(k, V)` subroutine of Algorithm 2 (`main.tex:529–546`), with line 543 repaired
to recurse over every unclosed child valley `V' ∈ C.childValleys V` (i.e., maximal subintervals
of `V \ C_{crit(V)}`, including boundary components). -/
noncomputable def fill {J : Type*} [Fintype J] {I : Instance J} (C : CriticalSetFamily I)
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs)
    (V : TimeInterval I.horizon) (st : RealignState I) : RealignState I := by
  classical
  exact if h2 : 2 ≤ C.critInterval V then
    let st₁ := fillWhile C k hk1 hkm V st
    let children := ((C.childValleys V).filter fun V' ↦
      V' ∉ st₁.closedOn k ∧ C.critInterval V' < C.critInterval V).toList
    -- Fold `fill` over all unclosed child valleys (well-founded on `C.critInterval V`).
    let rec go : (L : List (TimeInterval I.horizon)) →
        (∀ V' ∈ L, C.critInterval V' < C.critInterval V) → RealignState I → RealignState I
      | [], _, acc => acc
      | V' :: Vs, hlt, acc =>
        let acc' := fill C k hk1 hkm V' acc
        go Vs (fun W hW ↦ hlt W (List.mem_cons_of_mem V' hW)) acc'
    termination_by L _ _ => (2 * C.critInterval V, L.length)
    decreasing_by
      · exact Prod.Lex.left _ _ (by have := hlt V' (List.mem_cons_self ..); omega)
      · exact Prod.Lex.right _ (Nat.lt_succ_self _)
    go children (fun V' hV' ↦ by
      have hmem := Finset.mem_toList.mp hV'
      exact (Finset.mem_filter.mp hmem).2.2) st₁
  else st
termination_by (2 * C.critInterval V + 1, 0)
decreasing_by
  exact Prod.Lex.left _ _ (by omega)

/-- Outer `for`-loop of Algorithm 2 (`main.tex:523–527`), processing 1-indexed processors
`k, k - 1, ..., 1` downward. -/
noncomputable def realignDown {J : Type*} [Fintype J] {I : Instance J} (C : CriticalSetFamily I) :
    (k : ℕ) → k ≤ I.numProcs → RealignState I → RealignState I
  | 0, _, st => st
  | k + 1, hkm, st =>
    let stFilled := fill C (k + 1) (Nat.succ_pos k) hkm (TimeInterval.full I.horizon) st
    let stNext := finishProc stFilled
    realignDown C k (by omega) stNext

/-- Final state of Algorithm 2 (`alg:real`) starting from `RealignState.init C`. -/
noncomputable def realign {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) : RealignState I :=
  realignDown C I.numProcs le_rfl (RealignState.init C)

/-- The realigned multi-processor busy pattern `S_real` (`main.tex:503, 585`). -/
noncomputable def realPattern {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) : Fin I.numProcs → Fin (I.horizon + 1) → Bool :=
  (realign C).busy

/-- Semantic equation for `realPattern`. -/
theorem realPattern_eq_realign_busy {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) (p : Fin I.numProcs) (t : Fin (I.horizon + 1)) :
    realPattern C p t = (realign C).busy p t := by rfl

/-- States visited during the `while`-loop `fillWhile C k hk1 hkm V st`. -/
noncomputable def FillWhileVisits {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs)
    (V : TimeInterval I.horizon) (st target : RealignState I) : Prop := by
  classical
  let pk : Fin I.numProcs := ⟨k - 1, by omega⟩
  exact target = st ∨
    if hbad : ∃ B : TimeInterval I.horizon, IsLowDensityBusy C st k hk1 hkm V B then
      let B := Classical.choose hbad
      let c := C.critInterval V
      if hl : ∃ U : TimeInterval I.horizon, C.leftValley c B = some U ∧ 0 < st.sup U ∧
          idleCount ((closeValley st k hk1 hkm U).busy pk) < idleCount (st.busy pk) then
        FillWhileVisits C k hk1 hkm V (closeValley st k hk1 hkm (Classical.choose hl)) target
      else if hr : ∃ U : TimeInterval I.horizon, C.rightValley c B = some U ∧ 0 < st.sup U ∧
          idleCount ((closeValley st k hk1 hkm U).busy pk) < idleCount (st.busy pk) then
        FillWhileVisits C k hk1 hkm V (closeValley st k hk1 hkm (Classical.choose hr)) target
      else False
    else False
termination_by idleCount (st.busy ⟨k - 1, by omega⟩)
decreasing_by
  all_goals first | exact (Classical.choose_spec hl).2.2 | exact (Classical.choose_spec hr).2.2

/-- Every `fillWhile` call visits its starting state `st`. -/
theorem fillWhileVisits_self {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs)
    (V : TimeInterval I.horizon) (st : RealignState I) :
    FillWhileVisits C k hk1 hkm V st st := by
  rw [FillWhileVisits.eq_1 C]; exact Or.inl (rfl : st = st)

/-- States visited during the recursive `fill C k hk1 hkm V st` call. -/
noncomputable def FillVisits {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs)
    (V : TimeInterval I.horizon) (st target : RealignState I) : Prop := by
  classical
  exact if h2 : 2 ≤ C.critInterval V then
    let st₁ := fillWhile C k hk1 hkm V st
    let children := ((C.childValleys V).filter fun V' ↦
      V' ∉ st₁.closedOn k ∧ C.critInterval V' < C.critInterval V).toList
    let rec go : (L : List (TimeInterval I.horizon)) →
        (∀ V' ∈ L, C.critInterval V' < C.critInterval V) → RealignState I → Prop
      | [], _, acc => target = acc
      | V' :: Vs, hlt, acc =>
        FillVisits C k hk1 hkm V' acc target ∨
        go Vs (fun W hW ↦ hlt W (List.mem_cons_of_mem V' hW)) (fill C k hk1 hkm V' acc)
    termination_by L _ _ => (2 * C.critInterval V, L.length)
    decreasing_by
      · exact Prod.Lex.left _ _ (by have := hlt V' (List.mem_cons_self ..); omega)
      · exact Prod.Lex.right _ (Nat.lt_succ_self _)
    FillWhileVisits C k hk1 hkm V st target ∨
    go children (fun V' hV' ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hV')).2.2) st₁
  else target = st
termination_by (2 * C.critInterval V + 1, 0)
decreasing_by exact Prod.Lex.left _ _ (by omega)

/-- Every `fill` call visits its starting state `st`. -/
theorem fillVisits_self {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs)
    (V : TimeInterval I.horizon) (st : RealignState I) :
    FillVisits C k hk1 hkm V st st := by
  rw [FillVisits.eq_1]; split_ifs
  exacts [Or.inl (fillWhileVisits_self C k hk1 hkm V st), rfl]

/-- States visited during `realignDown C k hkm st`. -/
noncomputable def RealignVisits {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) :
    (k : ℕ) → k ≤ I.numProcs → RealignState I → RealignState I → Prop
  | 0, _, st, target => target = st
  | k + 1, hkm, st, target =>
    let stFilled := fill C (k + 1) (Nat.succ_pos k) hkm (TimeInterval.full I.horizon) st
    let stNext := finishProc stFilled
    FillVisits C (k + 1) (Nat.succ_pos k) hkm (TimeInterval.full I.horizon) st target ∨
      RealignVisits C k (by omega) stNext target

/-- Every `realignDown` call visits its starting state `st`. -/
theorem realignVisits_self {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) :
    ∀ (k : ℕ) (hkm : k ≤ I.numProcs) (st : RealignState I), RealignVisits C k hkm st st := fun
  | 0, _, st => (rfl : st = st)
  | k + 1, hkm, st => Or.inl (fillVisits_self C (k + 1) (Nat.succ_pos k) hkm _ st)

/-- Every `realignDown` call visits its returned terminal state. -/
theorem realignVisits_realignDown {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) :
    ∀ (k : ℕ) (hkm : k ≤ I.numProcs) (st : RealignState I),
      RealignVisits C k hkm st (realignDown C k hkm st) := fun
  | 0, _, st => (rfl : st = st)
  | k + 1, hkm, st => Or.inr (realignVisits_realignDown C k (by omega) _)

/-- Predicate characterizing every state visited during Algorithm 2 (`alg:real`) starting from
`RealignState.init C` (`main.tex:562–573`). -/
noncomputable def IsRealignStep {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) (st : RealignState I) : Prop :=
  RealignVisits C I.numProcs le_rfl (RealignState.init C) st

/-- The initial state `RealignState.init C` is a reachable step of Algorithm 2. -/
theorem isRealignStep_init {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) :
    IsRealignStep C (RealignState.init C) :=
  realignVisits_self C I.numProcs le_rfl (RealignState.init C)

/-- The terminal state `realign C` is a reachable step of Algorithm 2. -/
theorem isRealignStep_realign {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) :
    IsRealignStep C (realign C) :=
  realignVisits_realignDown C I.numProcs le_rfl (RealignState.init C)

/-! ### Auxiliary Invariants for `fillWhile`, `fill`, and `realignDown` -/

/-- Every valley closed on 1-indexed processor `k` has all its slots and both boundary neighbors
busy on processor `k`. -/
private def ClosedOnBusyAndNeighbors {J : Type*} {I : Instance J} (st : RealignState I)
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs) : Prop :=
  let pk : Fin I.numProcs := ⟨k - 1, by omega⟩
  ∀ U ∈ st.closedOn k,
    (∀ t ∈ U.toFinset, st.busy pk t = true) ∧
    (∀ h : 0 < U.lo.val, st.busy pk ⟨U.lo.val - 1, by omega⟩ = true) ∧
    (∀ h : U.hi.val + 1 ≤ I.horizon, st.busy pk ⟨U.hi.val + 1, by omega⟩ = true)

/-- Locality of changes made by `fillWhile` / `fill` inside a valley `V` on processor `k`. -/
private def LocalChangeIn {J : Type*} {I : Instance J} (st st' : RealignState I)
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs) (V : TimeInterval I.horizon) : Prop :=
  let pk : Fin I.numProcs := ⟨k - 1, by omega⟩
  st.closedOn k ⊆ st'.closedOn k ∧
  (∀ U ∈ st'.closedOn k, U ∈ st.closedOn k ∨ U.toFinset ⊆ V.toFinset) ∧
  (∀ t, st.busy pk t = true → st'.busy pk t = true) ∧
  (∀ p t, t ∉ V.toFinset → st'.busy p t = st.busy p t)

private theorem localChangeIn_refl {J : Type*} {I : Instance J} (st : RealignState I)
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs) (V : TimeInterval I.horizon) :
    LocalChangeIn st st k hk1 hkm V :=
  ⟨le_rfl, fun _ h ↦ Or.inl h, fun _ h ↦ h, fun _ _ _ ↦ rfl⟩

private theorem localChangeIn_trans {J : Type*} {I : Instance J} {st₁ st₂ st₃ : RealignState I}
    {k : ℕ} {hk1 : 1 ≤ k} {hkm : k ≤ I.numProcs} {V : TimeInterval I.horizon}
    (h12 : LocalChangeIn st₁ st₂ k hk1 hkm V) (h23 : LocalChangeIn st₂ st₃ k hk1 hkm V) :
    LocalChangeIn st₁ st₃ k hk1 hkm V :=
  ⟨h12.1.trans h23.1,
   fun U hU ↦ (h23.2.1 U hU).elim (h12.2.1 U) Or.inr,
   fun t ht ↦ h23.2.2.1 t (h12.2.2.1 t ht),
   fun p t ht ↦ (h23.2.2.2 p t ht).trans (h12.2.2.2 p t ht)⟩

private theorem localChangeIn_mono_valley {J : Type*} {I : Instance J} {st st' : RealignState I}
    {k : ℕ} {hk1 : 1 ≤ k} {hkm : k ≤ I.numProcs} {V₁ V₂ : TimeInterval I.horizon}
    (h12 : V₁.toFinset ⊆ V₂.toFinset) (hloc : LocalChangeIn st st' k hk1 hkm V₁) :
    LocalChangeIn st st' k hk1 hkm V₂ :=
  ⟨hloc.1,
   fun U hU ↦ (hloc.2.1 U hU).elim Or.inl (fun h ↦ Or.inr (h.trans h12)),
   hloc.2.2.1,
   fun p t ht ↦ hloc.2.2.2 p t (fun ht1 ↦ ht (h12 ht1))⟩

/-- `closeValley st k U` is a `LocalChangeIn` for any `V ⊇ U`, and preserves
`ClosedOnBusyAndNeighbors` whenever the boundary neighbors of `U` are already busy on `k`. -/
private theorem closeValley_local_and_closedBusy {J : Type*} {I : Instance J}
    {st : RealignState I} {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs)
    {V U : TimeInterval I.horizon} (hUV : U.toFinset ⊆ V.toFinset)
    (hcb : ClosedOnBusyAndNeighbors st k hk1 hkm)
    (hlo_busy : ∀ h : 0 < U.lo.val, st.busy ⟨k - 1, by omega⟩ ⟨U.lo.val - 1, by omega⟩ = true)
    (hhi_busy : ∀ h : U.hi.val + 1 ≤ I.horizon,
      st.busy ⟨k - 1, by omega⟩ ⟨U.hi.val + 1, by omega⟩ = true) :
    LocalChangeIn st (closeValley st k hk1 hkm U) k hk1 hkm V ∧
    ClosedOnBusyAndNeighbors (closeValley st k hk1 hkm U) k hk1 hkm := by
  let pk : Fin I.numProcs := ⟨k - 1, by omega⟩
  have hmono_k : ∀ t, st.busy pk t = true → (closeValley st k hk1 hkm U).busy pk t = true := by
    intro t ht
    rw [closeValley_busy]
    split_ifs with h
    · exact closeSlot_self hk1 hkm t
    · exact ht
  refine ⟨⟨?_, ?_, hmono_k, ?_⟩, ?_⟩
  · rw [closeValley_closedOn, Function.update_self]
    exact Finset.subset_insert U (st.closedOn k)
  · intro W hW
    rw [closeValley_closedOn, Function.update_self] at hW
    rcases Finset.mem_insert.mp hW with rfl | hW_old
    · exact Or.inr hUV
    · exact Or.inl hW_old
  · intro p t ht
    rw [closeValley_busy, ite_eq_right (fun htU ↦ ht (hUV htU))]
  · intro W hW
    rw [closeValley_closedOn, Function.update_self] at hW
    rcases Finset.mem_insert.mp hW with rfl | hW_old
    · refine ⟨fun t ht ↦ ?_, fun hpos ↦ hmono_k _ (hlo_busy hpos),
        fun hlt ↦ hmono_k _ (hhi_busy hlt)⟩
      rw [closeValley_busy, ite_eq_left ht]
      exact closeSlot_self hk1 hkm t
    · have hw := hcb W hW_old
      exact ⟨fun t ht ↦ hmono_k t (hw.1 t ht),
        fun hpos ↦ hmono_k _ (hw.2.1 hpos),
        fun hlt ↦ hmono_k _ (hw.2.2 hlt)⟩

/-- Helper: if `U` is a valley of `C_{crit(V)}` inside `V` (`2 ≤ crit(V)`, `critProc st V = k`),
then both boundary neighbors `U.lo - 1` and `U.hi + 1` are busy on processor `k` in `st`. -/
private theorem valleyOf_neighbors_busy {J : Type*} [Fintype J] {I : Instance J}
    {C : CriticalSetFamily I} {st₀ st : RealignState I}
    (hinv : RealignInv C st₀ st)
    {k : ℕ} (hk_eq : k = st.curProc) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs)
    {V U : TimeInterval I.horizon}
    (hV : C.IsValley V) (hV2 : 2 ≤ C.critInterval V)
    (hkV : critProc st V = k)
    (hUof : C.IsValleyOf (C.critInterval V) U) (hUV : U.toFinset ⊆ V.toFinset) :
    (∀ h : 0 < U.lo.val, st.busy ⟨k - 1, by omega⟩ ⟨U.lo.val - 1, by omega⟩ = true) ∧
    (∀ h : U.hi.val + 1 ≤ I.horizon,
      st.busy ⟨k - 1, by omega⟩ ⟨U.hi.val + 1, by omega⟩ = true) := by
  let pk : Fin I.numProcs := ⟨k - 1, by omega⟩
  have hidle := isIdleInterval_iff.mp hUof.1
  have hinv2 := invariant2_iff.mp hinv.inv2
  -- Helper for boundary slots `t ∈ C_{crit(V)}` inside or adjacent to `V`.
  have hbusy_of_mem_C : ∀ t : Fin (I.horizon + 1), t ∈ C.set (C.critInterval V) →
      (t ∈ V.toFinset ∨
        (∃ h : 0 < V.lo.val, t = ⟨V.lo.val - 1, by omega⟩) ∨
        (∃ h : V.hi.val + 1 ≤ I.horizon, t = ⟨V.hi.val + 1, by omega⟩)) →
      st.busy pk t = true := by
    intro t htC hpos_case
    rcases hpos_case with htV | ⟨hposV, rfl⟩ | ⟨hltV, rfl⟩
    · exact hinv2 V hV hV2 t (Finset.mem_inter.mpr ⟨htC, htV⟩) pk (by dsimp [pk]; omega)
    · let t0 : Fin (I.horizon + 1) := ⟨V.lo.val - 1, by omega⟩
      have hcrit_gt : C.critInterval V < C.crit t0 := hV.1 hposV
      obtain ⟨W', ⟨hW', htW', hcritW'⟩, _⟩ :=
        C.existsUnique_isValley_supset_same_crit ⟨t0, t0, le_rfl⟩
      have hcritW'_eq : C.critInterval W' = C.crit t0 := by
        rw [hcritW']
        apply le_antisymm
        · refine C.critInterval_le_iff.mpr fun s hs ↦ ?_
          rw [TimeInterval.mem_toFinset_iff] at hs
          rw [le_antisymm hs.2 hs.1]
        · exact C.crit_le_critInterval (TimeInterval.lo_mem_toFinset ⟨t0, t0, le_rfl⟩)
      have htW'_mem : t0 ∈ W'.toFinset := htW' (TimeInterval.lo_mem_toFinset ⟨t0, t0, le_rfl⟩)
      have hVW' : V.toFinset ⊆ W'.toFinset := by
        have hinter : (V.toFinset ∩ W'.toFinset).Nonempty := by
          by_contra hdisj_ne
          have hdisj : Disjoint W'.toFinset V.toFinset := by
            rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
            exact Finset.not_nonempty_iff_eq_empty.mp hdisj_ne
          exact not_mem_disjoint_valley_of_pred_lo C hW' hV hdisj hposV htW'_mem
        exact C.subset_isValley_of_inter hW' hinter (by omega)
      have hkW'_ge : k ≤ critProc st W' := by
        obtain ⟨hk', hle_cur, huncl, B₀, hB₀, hB₀V⟩ :=
          critProc_eligible_of_pos (st := st) (V := V) (by omega)
        rw [hkV] at huncl
        have huncl' : ∀ X ∈ st.closedOn k, ¬ W'.toFinset ⊆ X.toFinset :=
          fun X hX hW'X ↦ huncl X hX (hVW'.trans hW'X)
        exact le_critProc_of_eligible ⟨⟨hk1, hkm⟩, by omega, huncl', B₀,
          by simpa only [hkV] using hB₀, hB₀V.trans hVW'⟩
      have htCW' : t0 ∈ C.set (C.critInterval W') :=
        (C.mem_set_iff_le_crit (by omega) t0).mpr (by omega)
      exact hinv2 W' hW' (by omega) t0 (Finset.mem_inter.mpr ⟨htCW', htW'_mem⟩) pk
        (by dsimp [pk]; omega)
    · let t0 : Fin (I.horizon + 1) := ⟨V.hi.val + 1, by omega⟩
      have hcrit_gt : C.critInterval V < C.crit t0 := hV.2 hltV
      obtain ⟨W', ⟨hW', htW', hcritW'⟩, _⟩ :=
        C.existsUnique_isValley_supset_same_crit ⟨t0, t0, le_rfl⟩
      have hcritW'_eq : C.critInterval W' = C.crit t0 := by
        rw [hcritW']
        apply le_antisymm
        · refine C.critInterval_le_iff.mpr fun s hs ↦ ?_
          rw [TimeInterval.mem_toFinset_iff] at hs
          rw [le_antisymm hs.2 hs.1]
        · exact C.crit_le_critInterval (TimeInterval.lo_mem_toFinset ⟨t0, t0, le_rfl⟩)
      have htW'_mem : t0 ∈ W'.toFinset := htW' (TimeInterval.lo_mem_toFinset ⟨t0, t0, le_rfl⟩)
      have hVW' : V.toFinset ⊆ W'.toFinset := by
        have hinter : (V.toFinset ∩ W'.toFinset).Nonempty := by
          by_contra hdisj_ne
          have hdisj : Disjoint W'.toFinset V.toFinset := by
            rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
            exact Finset.not_nonempty_iff_eq_empty.mp hdisj_ne
          exact not_mem_disjoint_valley_of_succ_hi C hW' hV hdisj hltV htW'_mem
        exact C.subset_isValley_of_inter hW' hinter (by omega)
      have hkW'_ge : k ≤ critProc st W' := by
        obtain ⟨hk', hle_cur, huncl, B₀, hB₀, hB₀V⟩ :=
          critProc_eligible_of_pos (st := st) (V := V) (by omega)
        rw [hkV] at huncl
        have huncl' : ∀ X ∈ st.closedOn k, ¬ W'.toFinset ⊆ X.toFinset :=
          fun X hX hW'X ↦ huncl X hX (hVW'.trans hW'X)
        exact le_critProc_of_eligible ⟨⟨hk1, hkm⟩, by omega, huncl', B₀,
          by simpa only [hkV] using hB₀, hB₀V.trans hVW'⟩
      have htCW' : t0 ∈ C.set (C.critInterval W') :=
        (C.mem_set_iff_le_crit (by omega) t0).mpr (by omega)
      exact hinv2 W' hW' (by omega) t0 (Finset.mem_inter.mpr ⟨htCW', htW'_mem⟩) pk
        (by dsimp [pk]; omega)
  constructor
  · intro hpos
    have hmem : (⟨U.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∈ C.set (C.critInterval V) := by
      simpa using hidle.2.1 hpos
    refine hbusy_of_mem_C _ hmem ?_
    by_cases heq : U.lo = V.lo
    · right; left
      refine ⟨by rw [← heq]; exact hpos, Fin.ext (by simp [heq])⟩
    · left
      have h1 : V.lo.val ≤ U.lo.val :=
        ((TimeInterval.mem_toFinset_iff V).mp (hUV U.lo_mem_toFinset)).1
      have h2 : U.lo.val ≤ V.hi.val :=
        ((TimeInterval.mem_toFinset_iff V).mp (hUV U.lo_mem_toFinset)).2
      have hlt : V.lo.val < U.lo.val := lt_of_le_of_ne h1 (fun h ↦ heq (Fin.ext h.symm))
      exact (TimeInterval.mem_toFinset_iff V).mpr
        ⟨show V.lo.val ≤ U.lo.val - 1 by omega, show U.lo.val - 1 ≤ V.hi.val by omega⟩
  · intro hlt_d
    have hmem : (⟨U.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∈ C.set (C.critInterval V) := by
      simpa using hidle.2.2 hlt_d
    refine hbusy_of_mem_C _ hmem ?_
    by_cases heq : U.hi = V.hi
    · right; right
      refine ⟨by rw [← heq]; exact hlt_d, Fin.ext (by simp [heq])⟩
    · left
      have h1 : V.lo.val ≤ U.hi.val :=
        ((TimeInterval.mem_toFinset_iff V).mp (hUV U.hi_mem_toFinset)).1
      have h2 : U.hi.val ≤ V.hi.val :=
        ((TimeInterval.mem_toFinset_iff V).mp (hUV U.hi_mem_toFinset)).2
      have hlt : U.hi.val < V.hi.val := lt_of_le_of_ne h2 (fun h ↦ heq (Fin.ext h))
      exact (TimeInterval.mem_toFinset_iff V).mpr
        ⟨show V.lo.val ≤ U.hi.val + 1 by omega, show U.hi.val + 1 ≤ V.hi.val by omega⟩

/-- Helper: if `U` is the left or right valley of `C_{crit(V)}` and a busy interval `B ⊆ V` on
processor `k`, then `U` contains at least one idle slot on processor `k`, so closing `U`
strictly decreases `idleCount` on processor `k`. -/
private theorem closeValley_idleCount_lt {J : Type*} [Fintype J] {I : Instance J}
    {C : CriticalSetFamily I} {st₀ st : RealignState I}
    (hinv : RealignInv C st₀ st)
    {k : ℕ} (hk_eq : k = st.curProc) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs)
    {V B U : TimeInterval I.horizon}
    (hV : C.IsValley V) (hV2 : 2 ≤ C.critInterval V)
    (hkV : critProc st V = k)
    (hB : IsBusyInterval (st.busy ⟨k - 1, by omega⟩) B) (hBV : B.toFinset ⊆ V.toFinset)
    (hU : C.leftValley (C.critInterval V) B = some U ∨
          C.rightValley (C.critInterval V) B = some U) :
    (∃ t ∈ U.toFinset, st.busy ⟨k - 1, by omega⟩ t = false) ∧
    idleCount ((closeValley st k hk1 hkm U).busy ⟨k - 1, by omega⟩) <
      idleCount (st.busy ⟨k - 1, by omega⟩) := by
  let pk : Fin I.numProcs := ⟨k - 1, by omega⟩
  have hex_idle : ∃ t ∈ U.toFinset, st.busy pk t = false := by
    by_contra hall_busy
    push Not at hall_busy
    have hall_true : ∀ t ∈ U.toFinset, st.busy pk t = true :=
      fun t ht ↦ Bool.eq_true_of_not_eq_false (hall_busy t ht)
    rcases hU with hVl | hVr
    · have ⟨hUV, _⟩ := C.leftValley_subset_valley hV (by omega) hBV hVl
      obtain ⟨hne, hUof, hhi⟩ := C.leftValley_eq_some_iff.mp hVl
      have hnb := valleyOf_neighbors_busy hinv hk_eq hk1 hkm hV hV2 hkV hUof hUV
      set tMin := (B.toFinset ∩ C.set (C.critInterval V)).min' hne
      have htMin_B : tMin ∈ B.toFinset := (Finset.mem_inter.mp (Finset.min'_mem _ hne)).1
      let tPrev : Fin (I.horizon + 1) := ⟨U.lo.val - 1, by omega⟩
      have htPrev_C : tPrev ∈ C.set (C.critInterval V) := by
        simpa [tPrev] using (isIdleInterval_iff.mp hUof.1).2.1 hUof.2.1
      have htPrev_busy : st.busy pk tPrev = true := hnb.1 hUof.2.1
      -- Every slot in `[tPrev, tMin]` is busy on `pk`, so `tPrev ∈ B`!
      have hall_seg : ∀ s : Fin (I.horizon + 1), tPrev ≤ s → s ≤ tMin → st.busy pk s = true := by
        intro s h1 h2
        by_cases hs1 : s = tPrev
        · rw [hs1]; exact htPrev_busy
        · by_cases hs2 : s = tMin
          · rw [hs2]; exact hB.1 tMin htMin_B
          · refine hall_true s ((TimeInterval.mem_toFinset_iff U).mpr ⟨?_, ?_⟩)
            · have h1v : U.lo.val - 1 ≤ s.val := h1
              have hne1 : s.val ≠ U.lo.val - 1 := fun h ↦ hs1 (Fin.ext h)
              have := hUof.2.1
              change U.lo.val ≤ s.val
              omega
            · have h2v : s.val ≤ tMin.val := h2
              have hne2 : s.val ≠ tMin.val := fun h ↦ hs2 (Fin.ext h)
              change s.val ≤ U.hi.val
              omega
      have htPrev_B : tPrev ∈ B.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        have htPrev_le : tPrev ≤ tMin := by
          change U.lo.val - 1 ≤ tMin.val; have := U.lo_le_hi; omega
        refine ⟨?_, le_trans htPrev_le ((TimeInterval.mem_toFinset_iff B).mp htMin_B).2⟩
        by_contra hlt
        have hlt' : tPrev.val < B.lo.val := lt_of_not_ge hlt
        have hposB : 0 < B.lo.val := by omega
        have hBlo_le : B.lo.val ≤ tMin.val := ((TimeInterval.mem_toFinset_iff B).mp htMin_B).1
        have htrue := hall_seg ⟨B.lo.val - 1, by omega⟩
          (show tPrev.val ≤ B.lo.val - 1 by omega) (show B.lo.val - 1 ≤ tMin.val by omega)
        have hfalse := hB.2.1 hposB
        rw [hfalse] at htrue
        exact absurd htrue (by decide)
      have hle := Finset.min'_le (B.toFinset ∩ C.set (C.critInterval V)) tPrev
        (Finset.mem_inter.mpr ⟨htPrev_B, htPrev_C⟩)
      have : U.lo.val ≤ U.hi.val := U.lo_le_hi
      have : 0 < U.lo.val := hUof.2.1
      change tMin.val ≤ U.lo.val - 1 at hle
      omega
    · have ⟨hUV, _⟩ := C.rightValley_subset_valley hV (by omega) hBV hVr
      obtain ⟨hne, hUof, hlo⟩ := C.rightValley_eq_some_iff.mp hVr
      have hnb := valleyOf_neighbors_busy hinv hk_eq hk1 hkm hV hV2 hkV hUof hUV
      set tMax := (B.toFinset ∩ C.set (C.critInterval V)).max' hne
      have htMax_B : tMax ∈ B.toFinset := (Finset.mem_inter.mp (Finset.max'_mem _ hne)).1
      let tNext : Fin (I.horizon + 1) := ⟨U.hi.val + 1, by have := hUof.2.2; omega⟩
      have htNext_C : tNext ∈ C.set (C.critInterval V) := by
        simpa [tNext] using (isIdleInterval_iff.mp hUof.1).2.2 (by have := hUof.2.2; omega)
      have htNext_busy : st.busy pk tNext = true := hnb.2 (by have := hUof.2.2; omega)
      have hall_seg : ∀ s : Fin (I.horizon + 1), tMax ≤ s → s ≤ tNext → st.busy pk s = true := by
        intro s h1 h2
        by_cases hs1 : s = tMax
        · rw [hs1]; exact hB.1 tMax htMax_B
        · by_cases hs2 : s = tNext
          · rw [hs2]; exact htNext_busy
          · refine hall_true s ((TimeInterval.mem_toFinset_iff U).mpr ⟨?_, ?_⟩)
            · have h1v : tMax.val ≤ s.val := h1
              have hne1 : s.val ≠ tMax.val := fun h ↦ hs1 (Fin.ext h)
              change U.lo.val ≤ s.val
              omega
            · have h2v : s.val ≤ U.hi.val + 1 := h2
              have hne2 : s.val ≠ U.hi.val + 1 := fun h ↦ hs2 (Fin.ext h)
              change s.val ≤ U.hi.val
              omega
      have htNext_B : tNext ∈ B.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        refine ⟨le_trans ((TimeInterval.mem_toFinset_iff B).mp htMax_B).1
          (show tMax ≤ tNext by change tMax.val ≤ U.hi.val + 1; have := U.lo_le_hi; omega), ?_⟩
        by_contra hlt
        have hlt' : B.hi.val < tNext.val := lt_of_not_ge hlt
        have hltB : B.hi.val + 1 ≤ I.horizon := by
          have : tNext.val ≤ I.horizon := by have := hUof.2.2; dsimp [tNext]; omega
          omega
        have hBhi_ge : tMax.val ≤ B.hi.val := ((TimeInterval.mem_toFinset_iff B).mp htMax_B).2
        have htrue := hall_seg ⟨B.hi.val + 1, by omega⟩
          (show tMax.val ≤ B.hi.val + 1 by omega) (show B.hi.val + 1 ≤ tNext.val by omega)
        have hfalse := hB.2.2 hltB
        rw [hfalse] at htrue
        exact absurd htrue (by decide)
      have hle := Finset.le_max' (B.toFinset ∩ C.set (C.critInterval V)) tNext
        (Finset.mem_inter.mpr ⟨htNext_B, htNext_C⟩)
      have : U.lo.val ≤ U.hi.val := U.lo_le_hi
      change U.hi.val + 1 ≤ tMax.val at hle
      omega
  refine ⟨hex_idle, ?_⟩
  obtain ⟨t0, ht0U, ht0_false⟩ := hex_idle
  unfold idleCount
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rw [closeValley_busy] at ht
    by_cases htU : t ∈ U.toFinset
    · rw [ite_eq_left htU, closeSlot_self hk1 hkm t] at ht
      exact absurd ht (by decide)
    · rwa [ite_eq_right htU] at ht
  · intro heq
    have hmem : t0 ∈ Finset.univ.filter fun t ↦ (closeValley st k hk1 hkm U).busy pk t = false := by
      rw [heq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ t0, ht0_false⟩
    rw [Finset.mem_filter] at hmem
    rcases hmem with ⟨_, hmem⟩
    rw [closeValley_busy, ite_eq_left ht0U, closeSlot_self hk1 hkm t0] at hmem
    exact absurd hmem (by decide)

/-- Specification of `fillWhile` (proving **Lemma `lemma:s_real`**): under `RealignInv`, every
iteration finds a valid left or right valley with positive supply that strictly decreases
`idleCount`, preserves `RealignInv`, only closes child valleys of `V`, and terminates with NO
`IsLowDensityBusy` interval remaining in `V`. -/
private theorem fillWhile_spec {J : Type*} [Fintype J] {I : Instance J} {C : CriticalSetFamily I}
    {st₀ : RealignState I} {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs)
    {V : TimeInterval I.horizon} (hV : C.IsValley V) (hV2 : 2 ≤ C.critInterval V) :
    ∀ (st : RealignState I),
      RealignInv C st₀ st →
      k = st.curProc →
      ClosedOnBusyAndNeighbors st k hk1 hkm →
      (∀ U ∈ st.closedOn k, Disjoint U.toFinset V.toFinset ∨ C.IsChildValley V U) →
      let st' := fillWhile C k hk1 hkm V st
      RealignInv C st₀ st' ∧
      ClosedOnBusyAndNeighbors st' k hk1 hkm ∧
      LocalChangeIn st st' k hk1 hkm V ∧
      (∀ U ∈ st'.closedOn k, Disjoint U.toFinset V.toFinset ∨ C.IsChildValley V U) ∧
      (∀ B : TimeInterval I.horizon, ¬ IsLowDensityBusy C st' k hk1 hkm V B) ∧
      (∀ target : RealignState I,
        FillWhileVisits C k hk1 hkm V st target → RealignInv C st₀ target) := by
  intro st
  induction hrem : idleCount (st.busy ⟨k - 1, by omega⟩) using Nat.strongRecOn generalizing st with
  | ind n ih =>
    intro hinv hk_eq hcb hclosed_struct
    let pk : Fin I.numProcs := ⟨k - 1, by omega⟩
    rw [fillWhile.eq_1]
    by_cases hbad : ∃ B : TimeInterval I.horizon, IsLowDensityBusy C st k hk1 hkm V B
    · rw [dite_eq_left hbad]
      set B := Classical.choose hbad
      have hB_spec : IsLowDensityBusy C st k hk1 hkm V B := Classical.choose_spec hbad
      -- Since `B ⊆ V` is a full busy interval on `k` and no `U ∈ st.closedOn k` contains `V`:
      have huncl_V : ∀ U ∈ st.closedOn k, ¬ V.toFinset ⊆ U.toFinset := by
        intro U hU hVU
        rcases hclosed_struct U hU with hdisj | hch
        · exact Finset.disjoint_left.mp hdisj (hVU V.lo_mem_toFinset) V.lo_mem_toFinset
        · have hprops := C.isChildValley_props hV (by omega) hch
          have h1 := C.critInterval_mono hVU
          omega
      have hkV : critProc st V = k := by
        apply le_antisymm (hk_eq ▸ critProc_le_curProc st V)
        exact le_critProc_of_eligible ⟨⟨hk1, hkm⟩, by omega, huncl_V, B, hB_spec.1, hB_spec.2.1⟩
      -- By Invariant 3, `B` is a section of `C_{crit(V)}`.
      have hsec : C.IsSection (C.critInterval V) B := by
        have hinv3 := invariant3_iff.mp (inv3_of_inv2 hinv.inv2)
        have hB' : IsBusyInterval (st.busy ⟨critProc st V - 1,
            lt_of_lt_of_le (by omega) (critProc_le_numProcs st V)⟩) B := by
          simpa only [hkV] using hB_spec.1
        exact hinv3 V hV hV2 (by omega) B hB' hB_spec.2.1 hB_spec.2.2.1
      -- By Invariant 1 with `δ = 1`, `V_l` or `V_r` exists with `optSup V_l + optSup V_r ≥ 2`.
      have hdens : I.density (C.set (C.critInterval V) ∩ B.toFinset) ≤ (critProc st V : ℝ) - 1 := by
        have hle := I.density_le_peakDensity
          (Q' := C.set (C.critInterval V) ∩ B.toFinset) (Q := B.toFinset)
          Finset.inter_subset_right
        rw [hkV]
        linarith [hB_spec.2.2.2]
      have hres := invariant1_iff.mp hinv.inv1 V hV hV2 B hB_spec.2.1 hsec 1 le_rfl
        (by simpa using hdens)
      -- Helper: any chosen `U = V_l` or `V_r` with `0 < st.sup U` satisfies all preconditions!
      have hstep_ok : ∀ (U : TimeInterval I.horizon)
          (hU_lr : C.leftValley (C.critInterval V) B = some U ∨
                   C.rightValley (C.critInterval V) B = some U)
          (hU_sup : 0 < st.sup U),
          idleCount ((closeValley st k hk1 hkm U).busy pk) < idleCount (st.busy pk) ∧
          let st1 := closeValley st k hk1 hkm U
          RealignInv C st₀ st1 ∧
          ClosedOnBusyAndNeighbors st1 k hk1 hkm ∧
          LocalChangeIn st st1 k hk1 hkm V ∧
          (∀ W ∈ st1.closedOn k, Disjoint W.toFinset V.toFinset ∨ C.IsChildValley V W) := by
        intro U hU_lr hU_sup
        have ⟨⟨t0, ht0U, ht0_false⟩, hidle_lt⟩ :=
          closeValley_idleCount_lt hinv hk_eq hk1 hkm hV hV2 hkV hB_spec.1 hB_spec.2.1 hU_lr
        have ⟨hUof, hUV, hUch⟩ : C.IsValleyOf (C.critInterval V) U ∧
            U.toFinset ⊆ V.toFinset ∧ C.IsChildValley V U := by
          rcases hU_lr with hVl | hVr
          · have ⟨h1, h2⟩ := C.leftValley_subset_valley hV (by omega) hB_spec.2.1 hVl
            exact ⟨(C.leftValley_eq_some_iff.mp hVl).choose_spec.1, h1, h2⟩
          · have ⟨h1, h2⟩ := C.rightValley_subset_valley hV (by omega) hB_spec.2.1 hVr
            exact ⟨(C.rightValley_eq_some_iff.mp hVr).choose_spec.1, h1, h2⟩
        have hU_disj : ∀ W ∈ st.closedOn k, Disjoint W.toFinset U.toFinset := by
          intro W hW
          rcases hclosed_struct W hW with hdisj | hWch
          · exact hdisj.mono_right hUV
          · by_cases hWU : W = U
            · subst hWU
              have htrue := (hcb W hW).1 t0 ht0U
              rw [ht0_false] at htrue
              exact absurd htrue (by decide)
            · exact IsIdleInterval.disjoint_of_ne hWch hUch hWU
        have hnb := valleyOf_neighbors_busy hinv hk_eq hk1 hkm hV hV2 hkV hUof hUV
        have ⟨hloc1, hcb1⟩ := closeValley_local_and_closedBusy hk1 hkm hUV hcb hnb.1 hnb.2
        have hinv1 :=
          closeValley_preserves_inv hinv hk_eq hk1 hkm hV hV2 hkV hUof hUV hU_disj hU_sup
        refine ⟨hidle_lt, hinv1, hcb1, hloc1, fun W hW ↦ ?_⟩
        rw [closeValley_closedOn, Function.update_self] at hW
        rcases Finset.mem_insert.mp hW with rfl | hW_old
        · exact Or.inr hUch
        · exact hclosed_struct W hW_old
      -- At least one of `V_l` or `V_r` has `0 < st.sup U`!
      by_cases hl : ∃ U : TimeInterval I.horizon, C.leftValley (C.critInterval V) B = some U ∧
          0 < st.sup U ∧ idleCount ((closeValley st k hk1 hkm U).busy pk) < idleCount (st.busy pk)
      · rw [dite_eq_left hl]
        have hspec := Classical.choose_spec hl
        have h1 := hstep_ok (Classical.choose hl) (Or.inl hspec.1) hspec.2.1
        have hrec := ih (idleCount ((closeValley st k hk1 hkm (Classical.choose hl)).busy pk))
          (hrem ▸ h1.1) (closeValley st k hk1 hkm (Classical.choose hl)) rfl
          h1.2.1 (hk_eq.trans (closeValley_curProc ..).symm) h1.2.2.1 h1.2.2.2.2
        refine ⟨hrec.1, hrec.2.1, localChangeIn_trans h1.2.2.2.1 hrec.2.2.1,
          hrec.2.2.2.1, hrec.2.2.2.2.1, fun target hvis ↦ ?_⟩
        rw [FillWhileVisits.eq_1] at hvis
        rcases hvis with rfl | hvis
        · exact hinv
        · rw [dite_eq_left hbad] at hvis; dsimp only at hvis
          rw [dite_eq_left hl] at hvis; exact hrec.2.2.2.2.2 target hvis
      · rw [dite_eq_right hl]
        have hr : ∃ U : TimeInterval I.horizon, C.rightValley (C.critInterval V) B = some U ∧
            0 < st.sup U ∧
            idleCount ((closeValley st k hk1 hkm U).busy pk) < idleCount (st.busy pk) := by
          cases hVr : C.rightValley (C.critInterval V) B with
          | none =>
            cases hVl : C.leftValley (C.critInterval V) B with
            | none =>
              rw [hVl, hVr, optSup_none] at hres
              omega
            | some Ul =>
              rw [hVl, hVr, optSup_some, optSup_none] at hres
              have hsup_pos : 0 < st.sup Ul := by omega
              have h1 := hstep_ok Ul (Or.inl hVl) hsup_pos
              exact absurd ⟨Ul, hVl, hsup_pos, h1.1⟩ hl
          | some Ur =>
            have hsup_pos : 0 < st.sup Ur := by
              by_contra h0
              have hUr0 : st.sup Ur = 0 := by omega
              cases hVl : C.leftValley (C.critInterval V) B with
              | none =>
                rw [hVl, hVr, optSup_none, optSup_some, hUr0] at hres
                omega
              | some Ul =>
                rw [hVl, hVr, optSup_some, optSup_some, hUr0] at hres
                have hUl_pos : 0 < st.sup Ul := by omega
                have h1 := hstep_ok Ul (Or.inl hVl) hUl_pos
                exact absurd ⟨Ul, hVl, hUl_pos, h1.1⟩ hl
            have h1 := hstep_ok Ur (Or.inr hVr) hsup_pos
            exact ⟨Ur, rfl, hsup_pos, h1.1⟩
        rw [dite_eq_left hr]
        have hspec := Classical.choose_spec hr
        have h1 := hstep_ok (Classical.choose hr) (Or.inr hspec.1) hspec.2.1
        have hrec := ih (idleCount ((closeValley st k hk1 hkm (Classical.choose hr)).busy pk))
          (hrem ▸ h1.1) (closeValley st k hk1 hkm (Classical.choose hr)) rfl
          h1.2.1 (hk_eq.trans (closeValley_curProc ..).symm) h1.2.2.1 h1.2.2.2.2
        refine ⟨hrec.1, hrec.2.1, localChangeIn_trans h1.2.2.2.1 hrec.2.2.1,
          hrec.2.2.2.1, hrec.2.2.2.2.1, fun target hvis ↦ ?_⟩
        rw [FillWhileVisits.eq_1] at hvis
        rcases hvis with rfl | hvis
        · exact hinv
        · rw [dite_eq_left hbad] at hvis; dsimp only at hvis
          rw [dite_eq_right hl, dite_eq_left hr] at hvis; exact hrec.2.2.2.2.2 target hvis
    · rw [dite_eq_right hbad]
      push Not at hbad
      refine ⟨hinv, hcb, localChangeIn_refl st k hk1 hkm V, hclosed_struct, hbad,
        fun target hvis ↦ ?_⟩
      rw [FillWhileVisits.eq_1] at hvis
      rcases hvis with rfl | hvis
      · exact hinv
      · rw [dite_eq_right (not_exists.mpr hbad)] at hvis; exact False.elim hvis

/-- Target property established by `fill(k, V)` on every unclosed sub-valley `W ⊆ V` with
`2 ≤ crit(W)`. -/
private def PhiPropIn {J : Type*} [Fintype J] {I : Instance J} (C : CriticalSetFamily I)
    (st : RealignState I) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs)
    (V : TimeInterval I.horizon) : Prop :=
  ∀ W : TimeInterval I.horizon,
    C.IsValley W → 2 ≤ C.critInterval W → W.toFinset ⊆ V.toFinset →
    (∀ U ∈ st.closedOn k, ¬ W.toFinset ⊆ U.toFinset) →
    ∀ B : TimeInterval I.horizon,
      IsBusyInterval (st.busy ⟨k - 1, by omega⟩) B →
      B.toFinset ⊆ W.toFinset → C.critInterval B = C.critInterval W →
      (k : ℝ) - 1 < I.peakDensity B.toFinset

/-- Helper: if `st'` only changes `st` inside a valley `V₂` disjoint from valley `V₁`, then
`IsBusyInterval` for intervals inside `V₁` is identical in `st` and `st'`. -/
private theorem isBusyInterval_iff_of_localChange_disjoint {J : Type*} [Fintype J] {I : Instance J}
    {C : CriticalSetFamily I} {st st' : RealignState I}
    {k : ℕ} {hk1 : 1 ≤ k} {hkm : k ≤ I.numProcs} {V₁ V₂ : TimeInterval I.horizon}
    (hV₁ : C.IsValley V₁) (hV₂ : C.IsValley V₂) (hdisj : Disjoint V₁.toFinset V₂.toFinset)
    (hloc : LocalChangeIn st st' k hk1 hkm V₂)
    {p : Fin I.numProcs} {B : TimeInterval I.horizon} (hBV₁ : B.toFinset ⊆ V₁.toFinset) :
    IsBusyInterval (st'.busy p) B ↔ IsBusyInterval (st.busy p) B := by
  have hB_out : ∀ s ∈ B.toFinset, s ∉ V₂.toFinset := fun s hs ↦
    Finset.disjoint_left.mp hdisj (hBV₁ hs)
  have hlo_out : ∀ h : 0 < B.lo.val,
      (⟨B.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∉ V₂.toFinset := by
    intro hpos
    by_cases heq : B.lo = V₁.lo
    · have hfin : (⟨B.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) =
          ⟨V₁.lo.val - 1, by omega⟩ := Fin.ext (by simp [heq])
      rw [hfin]
      exact not_mem_disjoint_valley_of_pred_lo C hV₂ hV₁ hdisj.symm (by rw [← heq]; exact hpos)
    · have h1 : V₁.lo.val ≤ B.lo.val :=
        ((TimeInterval.mem_toFinset_iff V₁).mp (hBV₁ B.lo_mem_toFinset)).1
      have h2 : B.lo.val ≤ V₁.hi.val :=
        ((TimeInterval.mem_toFinset_iff V₁).mp (hBV₁ B.lo_mem_toFinset)).2
      have hlt : V₁.lo.val < B.lo.val := lt_of_le_of_ne h1 (fun h ↦ heq (Fin.ext h.symm))
      exact Finset.disjoint_left.mp hdisj ((TimeInterval.mem_toFinset_iff V₁).mpr
        ⟨show V₁.lo.val ≤ B.lo.val - 1 by omega, show B.lo.val - 1 ≤ V₁.hi.val by omega⟩)
  have hhi_out : ∀ h : B.hi.val + 1 ≤ I.horizon,
      (⟨B.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∉ V₂.toFinset := by
    intro hlt_d
    by_cases heq : B.hi = V₁.hi
    · have hfin : (⟨B.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) =
          ⟨V₁.hi.val + 1, by omega⟩ := Fin.ext (by simp [heq])
      rw [hfin]
      exact not_mem_disjoint_valley_of_succ_hi C hV₂ hV₁ hdisj.symm (by rw [← heq]; exact hlt_d)
    · have h1 : V₁.lo.val ≤ B.hi.val :=
        ((TimeInterval.mem_toFinset_iff V₁).mp (hBV₁ B.hi_mem_toFinset)).1
      have h2 : B.hi.val ≤ V₁.hi.val :=
        ((TimeInterval.mem_toFinset_iff V₁).mp (hBV₁ B.hi_mem_toFinset)).2
      have hlt : B.hi.val < V₁.hi.val := lt_of_le_of_ne h2 (fun h ↦ heq (Fin.ext h))
      exact Finset.disjoint_left.mp hdisj ((TimeInterval.mem_toFinset_iff V₁).mpr
        ⟨show V₁.lo.val ≤ B.hi.val + 1 by omega, show B.hi.val + 1 ≤ V₁.hi.val by omega⟩)
  constructor <;> rintro ⟨h1, h2, h3⟩
  · refine ⟨fun s hs ↦ by rw [← hloc.2.2.2 p s (hB_out s hs)]; exact h1 s hs,
      fun hpos ↦ by rw [← hloc.2.2.2 p _ (hlo_out hpos)]; exact h2 hpos,
      fun hlt_d ↦ by rw [← hloc.2.2.2 p _ (hhi_out hlt_d)]; exact h3 hlt_d⟩
  · refine ⟨fun s hs ↦ by rw [hloc.2.2.2 p s (hB_out s hs)]; exact h1 s hs,
      fun hpos ↦ by rw [hloc.2.2.2 p _ (hlo_out hpos)]; exact h2 hpos,
      fun hlt_d ↦ by rw [hloc.2.2.2 p _ (hhi_out hlt_d)]; exact h3 hlt_d⟩

/-- Specification of `fill C k hk1 hkm V st`: preserves `RealignInv`, `ClosedOnBusyAndNeighbors`,
`LocalChangeIn`, and establishes `PhiPropIn` on every unclosed valley `W ⊆ V` with `2 ≤ crit(W)`.
-/
private theorem fill_spec {J : Type*} [Fintype J] {I : Instance J} {C : CriticalSetFamily I}
    {st₀ : RealignState I} {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs) :
    ∀ (V : TimeInterval I.horizon) (st : RealignState I),
      C.IsValley V →
      RealignInv C st₀ st →
      k = st.curProc →
      ClosedOnBusyAndNeighbors st k hk1 hkm →
      (∀ U ∈ st.closedOn k, Disjoint U.toFinset V.toFinset) →
      let st' := fill C k hk1 hkm V st
      RealignInv C st₀ st' ∧
      ClosedOnBusyAndNeighbors st' k hk1 hkm ∧
      LocalChangeIn st st' k hk1 hkm V ∧
      PhiPropIn C st' k hk1 hkm V ∧
      (∀ target : RealignState I,
        FillVisits C k hk1 hkm V st target → RealignInv C st₀ target) := by
  intro V
  induction hc : C.critInterval V using Nat.strongRecOn generalizing V with
  | ind c ih =>
    intro st hV hinv hk_eq hcb hunent
    rw [fill.eq_1]
    by_cases h2 : 2 ≤ C.critInterval V
    · rw [dite_eq_left h2]
      set st₁ := fillWhile C k hk1 hkm V st
      have hfw := fillWhile_spec hk1 hkm hV h2 st hinv hk_eq hcb
        (fun U hU ↦ Or.inl (hunent U hU))
      have hcur₁ : k = st₁.curProc :=
        hk_eq.trans (hinv.curProc_eq.trans hfw.1.curProc_eq.symm)
      -- Analyze `fill.go` over any nodup list `L` of unclosed child valleys of `V`.
      have hgo : ∀ (L : List (TimeInterval I.horizon))
          (hlt : ∀ V' ∈ L, C.critInterval V' < C.critInterval V)
          (hnodup : L.Nodup)
          (hchL : ∀ V' ∈ L, C.IsChildValley V V')
          (acc : RealignState I),
          RealignInv C st₀ acc →
          k = acc.curProc →
          ClosedOnBusyAndNeighbors acc k hk1 hkm →
          (∀ V' ∈ L, ∀ U ∈ acc.closedOn k, Disjoint U.toFinset V'.toFinset) →
          let acc' := fill.go C k hk1 hkm V L hlt acc
          RealignInv C st₀ acc' ∧
          ClosedOnBusyAndNeighbors acc' k hk1 hkm ∧
          LocalChangeIn acc acc' k hk1 hkm V ∧
          (∀ V' ∈ L, PhiPropIn C acc' k hk1 hkm V') ∧
          (∀ s ∈ C.set (C.critInterval V),
            acc'.busy ⟨k - 1, by omega⟩ s = acc.busy ⟨k - 1, by omega⟩ s) ∧
          (∀ target : RealignState I,
            FillVisits.go C k hk1 hkm V target L hlt acc → RealignInv C st₀ target) := by
        intro L
        induction L with
        | nil =>
          intro hlt _ _ acc hinvA hkA hcbA _
          dsimp only
          rw [fill.go.eq_1]
          refine ⟨hinvA, hcbA, localChangeIn_refl acc k hk1 hkm V, (fun _ h ↦ by cases h),
            (fun _ _ ↦ rfl), fun target hvis ↦ ?_⟩
          rw [FillVisits.go.eq_1] at hvis
          exact hvis ▸ hinvA
        | cons V' Vs ihL =>
          intro hlt hnodup hchL acc hinvA hkA hcbA hunentL
          dsimp only
          rw [fill.go.eq_2]
          have hV'_ch : C.IsChildValley V V' := hchL V' (List.mem_cons_self ..)
          have hV'_props := C.isChildValley_props hV (by omega) hV'_ch
          have hfill1 := ih (C.critInterval V') (by rw [← hc]; exact hV'_props.2.2.1)
            V' rfl acc hV'_props.2.2.2 hinvA hkA hcbA (hunentL V' (List.mem_cons_self ..))
          set acc1 := fill C k hk1 hkm V' acc
          have hcur1 : k = acc1.curProc :=
            hkA.trans (hinvA.curProc_eq.trans hfill1.1.curProc_eq.symm)
          have hnodup_cons := List.nodup_cons.mp hnodup
          have hdisj_Vs : ∀ W ∈ Vs, Disjoint V'.toFinset W.toFinset := fun W hW ↦
            IsIdleInterval.disjoint_of_ne hV'_ch (hchL W (List.mem_cons_of_mem V' hW))
              (fun heq ↦ hnodup_cons.1 (heq ▸ hW))
          have hunent_Vs : ∀ W ∈ Vs, ∀ U ∈ acc1.closedOn k, Disjoint U.toFinset W.toFinset := by
            intro W hW U hU
            rcases hfill1.2.2.1.2.1 U hU with hU_old | hU_sub
            · exact hunentL W (List.mem_cons_of_mem V' hW) U hU_old
            · exact (hdisj_Vs W hW).mono_left hU_sub
          have hrec := ihL (fun W hW ↦ hlt W (List.mem_cons_of_mem V' hW)) hnodup_cons.2
            (fun W hW ↦ hchL W (List.mem_cons_of_mem V' hW)) acc1 hfill1.1 hcur1 hfill1.2.1
            hunent_Vs
          -- `acc'` only changes inside `Vs` (disjoint from `V'`), leaving `V'` untouched!
          have hloc_rest_disj : ∀ (s : Fin (I.horizon + 1)),
              (∀ W ∈ Vs, s ∉ W.toFinset) →
              ∀ p, (fill.go C k hk1 hkm V Vs
                  (fun W hW ↦ hlt W (List.mem_cons_of_mem V' hW)) acc1).busy p s =
                acc1.busy p s := by
            -- Prove a tiny general lemma on `fill.go` preserving slots outside all `W ∈ L`.
            suffices hgo_out : ∀ (M : List (TimeInterval I.horizon))
                (hltM : ∀ W ∈ M, C.critInterval W < C.critInterval V)
                (hchM : ∀ W ∈ M, C.IsChildValley V W)
                (stM : RealignState I),
                RealignInv C st₀ stM → k = stM.curProc →
                ClosedOnBusyAndNeighbors stM k hk1 hkm →
                (∀ W ∈ M, ∀ U ∈ stM.closedOn k, Disjoint U.toFinset W.toFinset) →
                M.Nodup →
                ∀ (s : Fin (I.horizon + 1)), (∀ W ∈ M, s ∉ W.toFinset) →
                  ∀ p, (fill.go C k hk1 hkm V M hltM stM).busy p s = stM.busy p s from
              hgo_out Vs _ (fun W hW ↦ hchL W (List.mem_cons_of_mem V' hW)) acc1 hfill1.1 hcur1
                hfill1.2.1 hunent_Vs hnodup_cons.2
            intro M
            induction M with
            | nil => intro _ _ stM _ _ _ _ _ s _ p; rw [fill.go.eq_1]
            | cons X Xs ihM =>
              intro hltM hchM stM hinvM hkM hcbM hunM hndM s hs p
              rw [fill.go.eq_2]
              have hX_props := C.isChildValley_props hV (by omega) (hchM X (List.mem_cons_self ..))
              have hfX := ih (C.critInterval X) (by rw [← hc]; exact hX_props.2.2.1)
                X rfl stM hX_props.2.2.2 hinvM hkM hcbM (hunM X (List.mem_cons_self ..))
              have hndX := List.nodup_cons.mp hndM
              have hcurX : k = (fill C k hk1 hkm X stM).curProc :=
                hkM.trans (hinvM.curProc_eq.trans hfX.1.curProc_eq.symm)
              have hunXs : ∀ W ∈ Xs, ∀ U ∈ (fill C k hk1 hkm X stM).closedOn k,
                  Disjoint U.toFinset W.toFinset := by
                intro W hW U hU
                rcases hfX.2.2.1.2.1 U hU with hU_old | hU_sub
                · exact hunM W (List.mem_cons_of_mem X hW) U hU_old
                · exact (IsIdleInterval.disjoint_of_ne (hchM X (List.mem_cons_self ..))
                    (hchM W (List.mem_cons_of_mem X hW))
                    (fun heq ↦ hndX.1 (heq ▸ hW))).mono_left hU_sub
              rw [ihM (fun W hW ↦ hltM W (List.mem_cons_of_mem X hW))
                (fun W hW ↦ hchM W (List.mem_cons_of_mem X hW)) (fill C k hk1 hkm X stM)
                hfX.1 hcurX hfX.2.1 hunXs hndX.2 s (fun W hW ↦ hs W (List.mem_cons_of_mem X hW)) p]
              exact hfX.2.2.1.2.2.2 p s (hs X (List.mem_cons_self ..))
          refine ⟨hrec.1, hrec.2.1,
            localChangeIn_trans (localChangeIn_mono_valley hV'_props.1 hfill1.2.2.1) hrec.2.2.1,
            fun W hW ↦ ?_, fun s hsC ↦ ?_, fun target hvis ↦ ?_⟩
          · rcases List.mem_cons.mp hW with hWV' | hW_Vs
            · rw [hWV']
              -- `PhiPropIn` on `V'` transferred from `acc1` to `acc'`!
              intro W0 hW0 hW02 hW0V' huncl0 B0 hB0 hB0W0 hcritB0
              have huncl1 : ∀ U ∈ acc1.closedOn k, ¬ W0.toFinset ⊆ U.toFinset :=
                fun U hU ↦ huncl0 U (hrec.2.2.1.1 hU)
              -- `B0` is already a busy interval in `acc1` (no `X ∈ Vs` touches `V'` or neighbors).
              have hB0_acc1 : IsBusyInterval (acc1.busy ⟨k - 1, by omega⟩) B0 := by
                have hB0V' : B0.toFinset ⊆ V'.toFinset := hB0W0.trans hW0V'
                have hB0_out : ∀ s ∈ B0.toFinset, ∀ X ∈ Vs, s ∉ X.toFinset :=
                  fun s hs X hX ↦ Finset.disjoint_left.mp (hdisj_Vs X hX) (hB0V' hs)
                have hlo_out : ∀ h : 0 < B0.lo.val, ∀ X ∈ Vs,
                    (⟨B0.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∉ X.toFinset := by
                  intro hpos X hX
                  have hX_val := (C.isChildValley_props hV (by omega)
                    (hchL X (List.mem_cons_of_mem V' hX))).2.2.2
                  by_cases heq : B0.lo = V'.lo
                  · have hfin : (⟨B0.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) =
                        ⟨V'.lo.val - 1, by omega⟩ := Fin.ext (by simp [heq])
                    rw [hfin]
                    exact not_mem_disjoint_valley_of_pred_lo C hX_val hV'_props.2.2.2
                      (hdisj_Vs X hX).symm (by rw [← heq]; exact hpos)
                  · have h1 : V'.lo.val ≤ B0.lo.val :=
                      ((TimeInterval.mem_toFinset_iff V').mp (hB0V' B0.lo_mem_toFinset)).1
                    have h2 : B0.lo.val ≤ V'.hi.val :=
                      ((TimeInterval.mem_toFinset_iff V').mp (hB0V' B0.lo_mem_toFinset)).2
                    have hlt' : V'.lo.val < B0.lo.val :=
                      lt_of_le_of_ne h1 (fun h ↦ heq (Fin.ext h.symm))
                    exact Finset.disjoint_left.mp (hdisj_Vs X hX)
                      ((TimeInterval.mem_toFinset_iff V').mpr
                        ⟨show V'.lo.val ≤ B0.lo.val - 1 by omega,
                         show B0.lo.val - 1 ≤ V'.hi.val by omega⟩)
                have hhi_out : ∀ h : B0.hi.val + 1 ≤ I.horizon, ∀ X ∈ Vs,
                    (⟨B0.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∉ X.toFinset := by
                  intro hlt_d X hX
                  have hX_val := (C.isChildValley_props hV (by omega)
                    (hchL X (List.mem_cons_of_mem V' hX))).2.2.2
                  by_cases heq : B0.hi = V'.hi
                  · have hfin : (⟨B0.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) =
                        ⟨V'.hi.val + 1, by omega⟩ := Fin.ext (by simp [heq])
                    rw [hfin]
                    exact not_mem_disjoint_valley_of_succ_hi C hX_val hV'_props.2.2.2
                      (hdisj_Vs X hX).symm (by rw [← heq]; exact hlt_d)
                  · have h1 : V'.lo.val ≤ B0.hi.val :=
                      ((TimeInterval.mem_toFinset_iff V').mp (hB0V' B0.hi_mem_toFinset)).1
                    have h2 : B0.hi.val ≤ V'.hi.val :=
                      ((TimeInterval.mem_toFinset_iff V').mp (hB0V' B0.hi_mem_toFinset)).2
                    have hlt' : B0.hi.val < V'.hi.val := lt_of_le_of_ne h2 (fun h ↦ heq (Fin.ext h))
                    exact Finset.disjoint_left.mp (hdisj_Vs X hX)
                      ((TimeInterval.mem_toFinset_iff V').mpr
                        ⟨show V'.lo.val ≤ B0.hi.val + 1 by omega,
                         show B0.hi.val + 1 ≤ V'.hi.val by omega⟩)
                refine ⟨fun s hs ↦ ?_, fun hpos ↦ ?_, fun hlt_d ↦ ?_⟩
                · rw [← hloc_rest_disj s (hB0_out s hs)]; exact hB0.1 s hs
                · rw [← hloc_rest_disj _ (hlo_out hpos)]; exact hB0.2.1 hpos
                · rw [← hloc_rest_disj _ (hhi_out hlt_d)]; exact hB0.2.2 hlt_d
              exact hfill1.2.2.2.1 W0 hW0 hW02 hW0V' huncl1 B0 hB0_acc1 hB0W0 hcritB0
            · exact hrec.2.2.2.1 W hW_Vs
          · rw [hrec.2.2.2.2.1 s hsC]
            exact hfill1.2.2.1.2.2.2 _ s (Finset.disjoint_right.mp hV'_props.2.1 hsC)
          · rw [FillVisits.go.eq_2] at hvis
            rcases hvis with hvis | hvis
            · exact hfill1.2.2.2.2 target hvis
            · exact hrec.2.2.2.2.2 target hvis
      -- Apply `hgo` to `children`.
      let childSet := (C.childValleys V).filter fun V' ↦
        V' ∉ st₁.closedOn k ∧ C.critInterval V' < C.critInterval V
      have hch_mem : ∀ V' ∈ childSet.toList, C.IsChildValley V V' := fun V' hV' ↦
        C.mem_childValleys_iff.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hV')).1
      have hunent_ch : ∀ V' ∈ childSet.toList, ∀ U ∈ st₁.closedOn k,
          Disjoint U.toFinset V'.toFinset := by
        intro V' hV' U hU
        have hV'_filt := Finset.mem_filter.mp (Finset.mem_toList.mp hV')
        have hV'_ch := C.mem_childValleys_iff.mp hV'_filt.1
        have hV'_props := C.isChildValley_props hV (by omega) hV'_ch
        rcases hfw.2.2.2.1 U hU with hdisj | hU_ch
        · exact hdisj.mono_right hV'_props.1
        · exact IsIdleInterval.disjoint_of_ne hU_ch hV'_ch (fun heq ↦ hV'_filt.2.1 (heq ▸ hU))
      have hres := hgo childSet.toList
        (fun V' hV' ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hV')).2.2)
        (Finset.nodup_toList childSet) hch_mem st₁ hfw.1 hcur₁ hfw.2.1 hunent_ch
      refine ⟨hres.1, hres.2.1, localChangeIn_trans hfw.2.2.1 hres.2.2.1, ?_, fun target hvis ↦ ?_⟩
      -- Prove `PhiPropIn` on `V` for the final state `st₂`!
      · intro W hW hW2 hWV huncl B hB hBW hcritB
        by_cases hWV_eq : C.critInterval W = C.critInterval V
        · -- Case A: `W = V` (`critInterval B = critInterval V`).
          have hW_eq : W = V := C.isValley_eq_of_inter_of_crit_eq hW hV
            ⟨W.lo, Finset.mem_inter.mpr ⟨W.lo_mem_toFinset, hWV W.lo_mem_toFinset⟩⟩ hWV_eq
          obtain ⟨t, htB, htc⟩ := C.exists_mem_crit_eq_critInterval B
          have htC : t ∈ C.set (C.critInterval V) :=
            (C.mem_set_iff_le_crit (by omega) t).mpr (by omega)
          have ht_st1 : st₁.busy ⟨k - 1, by omega⟩ t = true := by
            rw [← hres.2.2.2.2.1 t htC]
            exact hB.1 t htB
          obtain ⟨B', ⟨hB', htB'⟩, _⟩ := existsUnique_isBusyInterval_of_busy ht_st1
          have hB'_sub_B : B'.toFinset ⊆ B.toFinset := by
            have hmono := hres.2.2.1.2.2.1
            have hlo : B.lo ≤ B'.lo := by
              by_contra hlt
              have hlt' : B'.lo.val < B.lo.val := lt_of_not_ge hlt
              have hposB : 0 < B.lo.val := by omega
              have hmem : (⟨B.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∈ B'.toFinset := by
                rw [TimeInterval.mem_toFinset_iff]
                have h1 : B.lo.val ≤ t.val := ((TimeInterval.mem_toFinset_iff B).mp htB).1
                have h2 : t.val ≤ B'.hi.val := ((TimeInterval.mem_toFinset_iff B').mp htB').2
                exact ⟨show B'.lo.val ≤ B.lo.val - 1 by omega,
                  show B.lo.val - 1 ≤ B'.hi.val by omega⟩
              have htrue := hmono _ (hB'.1 _ hmem)
              have hfalse := hB.2.1 hposB
              rw [hfalse] at htrue
              exact absurd htrue (by decide)
            have hhi : B'.hi ≤ B.hi := by
              by_contra hlt
              have hlt' : B.hi.val < B'.hi.val := lt_of_not_ge hlt
              have hltB : B.hi.val + 1 ≤ I.horizon := by omega
              have hmem : (⟨B.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∈ B'.toFinset := by
                rw [TimeInterval.mem_toFinset_iff]
                have h1 : B'.lo.val ≤ t.val := ((TimeInterval.mem_toFinset_iff B').mp htB').1
                have h2 : t.val ≤ B.hi.val := ((TimeInterval.mem_toFinset_iff B).mp htB).2
                exact ⟨show B'.lo.val ≤ B.hi.val + 1 by omega,
                  show B.hi.val + 1 ≤ B'.hi.val by omega⟩
              have htrue := hmono _ (hB'.1 _ hmem)
              have hfalse := hB.2.2 hltB
              rw [hfalse] at htrue
              exact absurd htrue (by decide)
            intro s hs
            rw [TimeInterval.mem_toFinset_iff] at hs ⊢
            exact ⟨le_trans hlo hs.1, le_trans hs.2 hhi⟩
          have hB'_crit : C.critInterval B' = C.critInterval V := by
            apply le_antisymm (C.critInterval_mono (hB'_sub_B.trans (hBW.trans hWV)))
            have := C.crit_le_critInterval htB'
            omega
          have hnot_bad := hfw.2.2.2.2.1 B'
          have hgt : (k : ℝ) - 1 < I.peakDensity B'.toFinset := by
            by_contra hle
            exact hnot_bad ⟨hB', hB'_sub_B.trans (hBW.trans hWV), hB'_crit, not_lt.mp hle⟩
          exact lt_of_lt_of_le hgt (I.peakDensity_mono hB'_sub_B)
        · -- Case B: `critInterval W < critInterval V`, `W ⊆ V'` for unique unclosed child `V'`.
          have hlt_WV : C.critInterval W < C.critInterval V :=
            lt_of_le_of_ne (C.critInterval_mono hWV) hWV_eq
          obtain ⟨V', ⟨hV'_ch, hWV'⟩, _⟩ := C.existsUnique_childValley_supset hWV hlt_WV
          have hV'_props := C.isChildValley_props hV (by omega) hV'_ch
          have hV'_uncl : V' ∉ st₁.closedOn k := fun hmem ↦
            huncl V' (hres.2.2.1.1 hmem) hWV'
          have hV'_in : V' ∈ childSet.toList := by
            rw [Finset.mem_toList]
            exact Finset.mem_filter.mpr
              ⟨C.mem_childValleys_iff.mpr hV'_ch, hV'_uncl, hV'_props.2.2.1⟩
          exact hres.2.2.2.1 V' hV'_in W hW hW2 hWV' huncl B hB hBW hcritB
      · rw [FillVisits.eq_1, dite_eq_left h2] at hvis
        rcases hvis with hvis | hvis
        · exact hfw.2.2.2.2.2 target hvis
        · exact hres.2.2.2.2.2 target hvis
    · rw [dite_eq_right h2]
      refine ⟨hinv, hcb, localChangeIn_refl st k hk1 hkm V,
        (fun W _ hW2 hWV _ _ _ _ _ ↦ by have := C.critInterval_mono hWV; omega),
        fun target hvis ↦ ?_⟩
      rw [FillVisits.eq_1, dite_eq_right h2] at hvis
      exact hvis ▸ hinv

/-- Specification of `realignDown` (`alg:real` outer loop): preserves `RealignInv`, never
modifies processors `> k`, and establishes `lemma:phi_prop` on all processors `1 .. k`. -/
private theorem realignDown_spec {J : Type*} [Fintype J] {I : Instance J}
    {C : CriticalSetFamily I} :
    ∀ (k : ℕ) (hkm : k ≤ I.numProcs) (st : RealignState I),
      RealignInv C st st →
      st.curProc = k →
      let st' := realignDown C k hkm st
      RealignInv C st' st' ∧
      st'.curProc = 0 ∧
      (∀ p : Fin I.numProcs, k < p.val + 1 → ∀ t, st'.busy p t = st.busy p t) ∧
      (∀ p : Fin I.numProcs, p.val + 1 ≤ k →
        ∀ B : TimeInterval I.horizon,
          IsBusyInterval (st'.busy p) B → 2 ≤ C.critInterval B →
          (p.val + 1 : ℝ) - 1 < I.peakDensity B.toFinset) ∧
      (∀ target : RealignState I,
        RealignVisits C k hkm st target → ∃ st₀, RealignInv C st₀ target) := by
  intro k
  induction k with
  | zero =>
    intro _ st hinv hcur
    dsimp only [realignDown]
    exact ⟨hinv, hcur, fun _ _ _ ↦ rfl, (fun p hp ↦ by omega), fun target h ↦ ⟨st, h ▸ hinv⟩⟩
  | succ k ih =>
    intro hkm st hinv hcur
    simp only [realignDown]
    have hcb0 : ClosedOnBusyAndNeighbors st (k + 1) (Nat.succ_pos k) hkm := by
      intro U hU
      rw [← hcur] at hU
      rw [hinv.closedOn_init_empty] at hU
      exact absurd hU (Finset.notMem_empty U)
    have hunent0 : ∀ U ∈ st.closedOn (k + 1),
        Disjoint U.toFinset (TimeInterval.full I.horizon).toFinset := by
      intro U hU
      rw [← hcur] at hU
      rw [hinv.closedOn_init_empty] at hU
      exact absurd hU (Finset.notMem_empty U)
    have hfill := fill_spec (Nat.succ_pos k) hkm (TimeInterval.full I.horizon) st
      C.isValley_full hinv hcur.symm hcb0 hunent0
    set stF := fill C (k + 1) (Nat.succ_pos k) hkm (TimeInterval.full I.horizon) st
    have hcurF : stF.curProc = k + 1 := by
      have := hfill.1.curProc_eq
      omega
    have hfin := finishProc_preserves_inv hfill.1 (by omega)
    set stN := finishProc stF
    have hcurN : stN.curProc = k := by
      rw [finishProc_curProc, hcurF]
      omega
    have hrec := ih (by omega) stN hfin hcurN
    -- Also `fill C (k + 1)` never modifies processors strictly above `k + 1`!
    have hgt_fill : ∀ (V : TimeInterval I.horizon) (s0 : RealignState I)
        (p : Fin I.numProcs), k + 1 < p.val + 1 →
        ∀ t, (fill C (k + 1) (Nat.succ_pos k) hkm V s0).busy p t = s0.busy p t := by
      have hgt_fw : ∀ (V : TimeInterval I.horizon) (s0 : RealignState I)
          (p : Fin I.numProcs), k + 1 < p.val + 1 →
          ∀ t, (fillWhile C (k + 1) (Nat.succ_pos k) hkm V s0).busy p t = s0.busy p t := by
        intro V s0
        induction hrem : idleCount (s0.busy ⟨k + 1 - 1, by omega⟩) using Nat.strongRecOn
            generalizing s0 with
        | ind n ihw =>
          intro p hgt t
          rw [fillWhile.eq_1]
          by_cases h1 : ∃ B : TimeInterval I.horizon,
              IsLowDensityBusy C s0 (k + 1) (Nat.succ_pos k) hkm V B
          · rw [dite_eq_left h1]
            dsimp only
            by_cases h2 : ∃ U : TimeInterval I.horizon,
                C.leftValley (C.critInterval V) (Classical.choose h1) = some U ∧ 0 < s0.sup U ∧
                idleCount ((closeValley s0 (k + 1) (Nat.succ_pos k) hkm U).busy
                    ⟨k + 1 - 1, by omega⟩) <
                  idleCount (s0.busy ⟨k + 1 - 1, by omega⟩)
            · rw [dite_eq_left h2]
              have hspec := Classical.choose_spec h2
              rw [ihw _ (hrem ▸ hspec.2.2) _ rfl p hgt t, closeValley_busy]
              split_ifs with htU
              · exact closeSlot_of_gt (Nat.succ_pos k) hkm t hgt
              · rfl
            · rw [dite_eq_right h2]
              by_cases h3 : ∃ U : TimeInterval I.horizon,
                  C.rightValley (C.critInterval V) (Classical.choose h1) = some U ∧ 0 < s0.sup U ∧
                  idleCount ((closeValley s0 (k + 1) (Nat.succ_pos k) hkm U).busy
                      ⟨k + 1 - 1, by omega⟩) <
                    idleCount (s0.busy ⟨k + 1 - 1, by omega⟩)
              · rw [dite_eq_left h3]
                have hspec := Classical.choose_spec h3
                rw [ihw _ (hrem ▸ hspec.2.2) _ rfl p hgt t, closeValley_busy]
                split_ifs with htU
                · exact closeSlot_of_gt (Nat.succ_pos k) hkm t hgt
                · rfl
              · rw [dite_eq_right h3]
          · rw [dite_eq_right h1]
      intro V
      induction hc : C.critInterval V using Nat.strongRecOn generalizing V with
      | ind c ihf =>
        intro s0 p hgt t
        rw [fill.eq_1]
        by_cases h2 : 2 ≤ C.critInterval V
        · rw [dite_eq_left h2]
          dsimp only
          have hgo_gt : ∀ (L : List (TimeInterval I.horizon))
              (hlt : ∀ V' ∈ L, C.critInterval V' < C.critInterval V) (acc : RealignState I),
              (fill.go C (k + 1) (Nat.succ_pos k) hkm V L hlt acc).busy p t = acc.busy p t := by
            intro L
            induction L with
            | nil => intro _ acc; rw [fill.go.eq_1]
            | cons V' Vs ihL =>
              intro hlt acc
              rw [fill.go.eq_2]
              rw [ihL _ _, ihf (C.critInterval V')
                (by rw [← hc]; exact hlt V' (List.mem_cons_self ..))
                V' rfl acc p hgt t]
          rw [hgo_gt, hgt_fw V s0 p hgt t]
        · rw [dite_eq_right h2]
    refine ⟨hrec.1, hrec.2.1, ?_, ?_, ?_⟩
    · intro p hgt t
      rw [hrec.2.2.1 p (by omega) t, finishProc_busy, hgt_fill _ st p hgt t]
    · intro p hp B hB hB2
      rcases lt_or_eq_of_le hp with hlt | heq
      · exact hrec.2.2.2.1 p (by omega) B hB hB2
      · -- `p.val + 1 = k + 1`: `st'.busy p = stF.busy p`, so apply `hfill.2.2.2.1`!
        have hp_same : ∀ t, (realignDown C k (by omega) stN).busy p t = stF.busy p t := fun t ↦ by
          rw [hrec.2.2.1 p (by omega) t, finishProc_busy]
        have hB_stF : IsBusyInterval (stF.busy ⟨k, by omega⟩) B := by
          have hp_eq : p = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [← hp_eq]
          exact ⟨fun t ht ↦ by rw [← hp_same t]; exact hB.1 t ht,
            fun hpos ↦ by rw [← hp_same _]; exact hB.2.1 hpos,
            fun hlt_d ↦ by rw [← hp_same _]; exact hB.2.2 hlt_d⟩
        obtain ⟨W, ⟨hW, hBW, hcritW⟩, _⟩ := C.existsUnique_isValley_supset_same_crit B
        have hWT : W.toFinset ⊆ (TimeInterval.full I.horizon).toFinset := by
          rw [TimeInterval.toFinset_full]
          exact Finset.subset_univ _
        have huncl : ∀ U ∈ stF.closedOn (k + 1), ¬ W.toFinset ⊆ U.toFinset := by
          intro U hU hWU
          have hprops := hfill.1.closedOn_props (k + 1) U hU
          have hcbU := hfill.2.1 U hU
          have hBU : B.toFinset ⊆ U.toFinset := hBW.trans hWU
          have hposB : 0 < B.lo.val := by
            have := ((TimeInterval.mem_toFinset_iff U).mp (hBU B.lo_mem_toFinset)).1
            omega
          have hprev_true : stF.busy ⟨k, by omega⟩ ⟨B.lo.val - 1, by omega⟩ = true := by
            by_cases hBlo_eq : B.lo = U.lo
            · have hfin : (⟨B.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) =
                  ⟨U.lo.val - 1, by omega⟩ := Fin.ext (by simp [hBlo_eq])
              rw [hfin]
              exact hcbU.2.1 hprops.2.1
            · have h1 : U.lo.val ≤ B.lo.val :=
                ((TimeInterval.mem_toFinset_iff U).mp (hBU B.lo_mem_toFinset)).1
              have h2 : B.lo.val ≤ U.hi.val :=
                ((TimeInterval.mem_toFinset_iff U).mp (hBU B.lo_mem_toFinset)).2
              have hlt' : U.lo.val < B.lo.val :=
                lt_of_le_of_ne h1 (fun h ↦ hBlo_eq (Fin.ext h.symm))
              exact hcbU.1 _ ((TimeInterval.mem_toFinset_iff U).mpr
                ⟨show U.lo.val ≤ B.lo.val - 1 by omega, show B.lo.val - 1 ≤ U.hi.val by omega⟩)
          have hfalse := hB_stF.2.1 hposB
          rw [hfalse] at hprev_true
          exact absurd hprev_true (by decide)
        have hphi := hfill.2.2.2.1 W hW (by omega) hWT huncl B hB_stF hBW hcritW.symm
        have hp_val : p.val = k := by omega
        simpa [hp_val] using hphi
    · intro target h
      rcases h with h | h
      · exact ⟨st, hfill.2.2.2.2 target h⟩
      · exact hrec.2.2.2.2 target h

/-! ### Main Theorems of Section 5 (`lemma:invariant`, `lemma:s_real`, `lemma:phi_prop`,
`lemma:engagements`) and Cost Bounds -/

/-- **Lemma `lemma:invariant`** (`main.tex:562–582, 855–990`): at every reachable step `st`
during the realignment of `S_aug` (`IsRealignStep C st`), Invariants 1, 2, and 3 hold for every
valley `V` with `crit(V) ≥ 2`. -/
theorem lemma_invariant {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {st : RealignState I} (hst : IsRealignStep C st) :
    Invariant1 C st ∧ Invariant2 C st ∧ Invariant3 C st := by
  have hspec := realignDown_spec I.numProcs le_rfl (RealignState.init C)
    (realignInv_init hfeas C) (RealignState.init_curProc C)
  obtain ⟨st₀, hinv⟩ := hspec.2.2.2.2 st hst
  exact ⟨hinv.inv1, hinv.inv2, inv3_of_inv2 hinv.inv2⟩

/-- **Lemma `lemma:s_real`** (`main.tex:584–586, 992–998`): Algorithm 2 terminates cleanly on
every feasible instance and produces a well-defined final state `realign C` (with `curProc = 0`
and full `RealignInv`). -/
theorem lemma_s_real {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I) :
    (realign C).curProc = 0 ∧ RealignInv C (realign C) (realign C) := by
  have hspec := realignDown_spec I.numProcs le_rfl (RealignState.init C)
    (realignInv_init hfeas C) (RealignState.init_curProc C)
  exact ⟨hspec.2.1, hspec.1⟩

/-- **Lemma `lemma:phi_prop`** (`main.tex:588–602`): for every processor `p` (1-indexed `p.val + 1`)
and every busy interval `B` on `p` in `S_real` with `crit(B) ≥ 2`, `φ̂(B) > (p.val + 1) - 1`. -/
theorem lemma_phi_prop {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    (p : Fin I.numProcs) {B : TimeInterval I.horizon}
    (hB : IsBusyInterval (realPattern C p) B) (hB2 : 2 ≤ C.critInterval B) :
    ((p.val + 1 : ℕ) : ℝ) - 1 < I.peakDensity B.toFinset := by
  have hspec := realignDown_spec I.numProcs le_rfl (RealignState.init C)
    (realignInv_init hfeas C) (RealignState.init_curProc C)
  have h := hspec.2.2.2.1 p p.isLt B hB hB2
  simpa using h

/-- **Lemma `lemma:engagements`** (`main.tex:608–633`): every engagement time `t` of any processor
`p` in `S_real` was already an engagement time of some processor `q` in `S_aug`. -/
theorem lemma_engagements {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {p : Fin I.numProcs} {t : Fin (I.horizon + 1)}
    (heng : IsEngagement (realPattern C p) t) :
    ∃ q : Fin I.numProcs, IsEngagement (augPattern C q) t :=
  (lemma_s_real hfeas C).2.engagements_sub_aug t p heng

/-- Every slot has at least as many busy processors in `S_real` as in `S_pltr`
(`main.tex:708–711`). -/
theorem busyCount_pltr_le_realPattern {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I) (t : Fin (I.horizon + 1)) :
    busyCount (pltrSchedule I).busyPattern t ≤ busyCount (realPattern C) t :=
  (lemma_s_real hfeas C).2.busyCount_ge_pltr t

/-- Every slot has at most `2 * vol(t)` busy processors in `S_real` (`main.tex:700–706`). -/
theorem busyCount_realPattern_le_two_mul {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I) (t : Fin (I.horizon + 1)) :
    busyCount (realPattern C) t ≤ 2 * busyCount (pltrSchedule I).busyPattern t := by
  have hinv := (lemma_s_real hfeas C).2
  have h1 := hinv.busyCount_le_max t
  have h2 := busyCount_augPattern_le_two_mul hfeas C t
  have h3 := hinv.totalClosedAt_le t
  exact le_trans h1 (max_le h2 h3)

/-- Total busy slots of `S_real` across all processors is at most `2 * P` (`main.tex:700`). -/
theorem sum_busySlots_realPattern_le_two_mul {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I) :
    ∑ p : Fin I.numProcs, busySlots (realPattern C p) ≤ 2 * I.totalProcVol := by
  have htf := theorem_feasibility I hfeas
  rw [sum_busySlots_eq_sum_busyCount, ← htf.1.vol_univ, htf.1.vol_eq_sum_busyCount,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦ busyCount_realPattern_le_two_mul hfeas C t

/-- If no valley closed during `realign C` contains slot `t`, then `S_real` coincides with `S_aug`
at `t` on every processor (used in Lemma `lemma:constellation`, `main.tex:646–648`). -/
theorem realPattern_eq_augPattern_of_not_closed {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) {t : Fin (I.horizon + 1)}
    (hnot : ∀ j, ∀ U ∈ (realign C).closedOn j, t ∉ U.toFinset)
    (p : Fin I.numProcs) :
    realPattern C p t = augPattern C p t := by
  -- Prove the general claim: at any slot `t` outside all closed valleys added by `realignDown`,
  -- `busy` does not change.
  have hfw_eq : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs)
      (V : TimeInterval I.horizon) (s0 : RealignState I),
      (∀ U ∈ (fillWhile C k hk1 hkm V s0).closedOn k, t ∉ U.toFinset) →
      (fillWhile C k hk1 hkm V s0).busy p t = s0.busy p t ∧
      ∀ j, s0.closedOn j ⊆ (fillWhile C k hk1 hkm V s0).closedOn j := by
    intro k hk1 hkm V s0
    induction hrem : idleCount (s0.busy ⟨k - 1, by omega⟩) using Nat.strongRecOn
        generalizing s0 with
    | ind n ihw =>
      intro hno
      rw [fillWhile.eq_1] at hno ⊢
      by_cases h1 : ∃ B : TimeInterval I.horizon, IsLowDensityBusy C s0 k hk1 hkm V B
      · rw [dite_eq_left h1] at hno ⊢
        dsimp only at hno ⊢
        by_cases h2 : ∃ U : TimeInterval I.horizon,
            C.leftValley (C.critInterval V) (Classical.choose h1) = some U ∧ 0 < s0.sup U ∧
            idleCount ((closeValley s0 k hk1 hkm U).busy ⟨k - 1, by omega⟩) <
              idleCount (s0.busy ⟨k - 1, by omega⟩)
        · rw [dite_eq_left h2] at hno ⊢
          have hspec := Classical.choose_spec h2
          set U := Classical.choose h2
          have hrec := ihw _ (hrem ▸ hspec.2.2) (closeValley s0 k hk1 hkm U) rfl hno
          have htU : t ∉ U.toFinset := by
            have hmemU : U ∈ (closeValley s0 k hk1 hkm U).closedOn k := by
              rw [closeValley_closedOn, Function.update_self]; exact Finset.mem_insert_self _ _
            exact hno U (hrec.2 k hmemU)
          refine ⟨by rw [hrec.1, closeValley_busy, ite_eq_right htU], fun j ↦ ?_⟩
          refine Finset.Subset.trans ?_ (hrec.2 j)
          rw [closeValley_closedOn]
          by_cases hjk : j = k
          · subst hjk; rw [Function.update_self]; exact Finset.subset_insert _ _
          · rw [Function.update_of_ne hjk]
        · rw [dite_eq_right h2] at hno ⊢
          by_cases h3 : ∃ U : TimeInterval I.horizon,
              C.rightValley (C.critInterval V) (Classical.choose h1) = some U ∧ 0 < s0.sup U ∧
              idleCount ((closeValley s0 k hk1 hkm U).busy ⟨k - 1, by omega⟩) <
                idleCount (s0.busy ⟨k - 1, by omega⟩)
          · rw [dite_eq_left h3] at hno ⊢
            have hspec := Classical.choose_spec h3
            set U := Classical.choose h3
            have hrec := ihw _ (hrem ▸ hspec.2.2) (closeValley s0 k hk1 hkm U) rfl hno
            have htU : t ∉ U.toFinset := by
              have hmemU : U ∈ (closeValley s0 k hk1 hkm U).closedOn k := by
                rw [closeValley_closedOn, Function.update_self]; exact Finset.mem_insert_self _ _
              exact hno U (hrec.2 k hmemU)
            refine ⟨by rw [hrec.1, closeValley_busy, ite_eq_right htU], fun j ↦ ?_⟩
            refine Finset.Subset.trans ?_ (hrec.2 j)
            rw [closeValley_closedOn]
            by_cases hjk : j = k
            · subst hjk; rw [Function.update_self]; exact Finset.subset_insert _ _
            · rw [Function.update_of_ne hjk]
          · rw [dite_eq_right h3]
            exact ⟨rfl, fun _ ↦ le_rfl⟩
      · rw [dite_eq_right h1]
        exact ⟨rfl, fun _ ↦ le_rfl⟩
  have hfill_eq : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs)
      (V : TimeInterval I.horizon) (s0 : RealignState I),
      (∀ U ∈ (fill C k hk1 hkm V s0).closedOn k, t ∉ U.toFinset) →
      (fill C k hk1 hkm V s0).busy p t = s0.busy p t ∧
      ∀ j, s0.closedOn j ⊆ (fill C k hk1 hkm V s0).closedOn j := by
    intro k hk1 hkm V
    induction hc : C.critInterval V using Nat.strongRecOn generalizing V with
    | ind c ihf =>
      intro s0 hno
      rw [fill.eq_1] at hno ⊢
      by_cases h2 : 2 ≤ C.critInterval V
      · rw [dite_eq_left h2] at hno ⊢
        dsimp only at hno ⊢
        have hgo_eq : ∀ (L : List (TimeInterval I.horizon))
            (hlt : ∀ V' ∈ L, C.critInterval V' < C.critInterval V) (acc : RealignState I),
            (∀ U ∈ (fill.go C k hk1 hkm V L hlt acc).closedOn k, t ∉ U.toFinset) →
            (fill.go C k hk1 hkm V L hlt acc).busy p t = acc.busy p t ∧
            ∀ j, acc.closedOn j ⊆ (fill.go C k hk1 hkm V L hlt acc).closedOn j := by
          intro L
          induction L with
          | nil =>
            intro _ acc _
            rw [fill.go.eq_1]
            exact ⟨rfl, fun _ ↦ le_rfl⟩
          | cons V' Vs ihL =>
            intro hlt acc hnoL
            rw [fill.go.eq_2] at hnoL ⊢
            have hrec := ihL _ (fill C k hk1 hkm V' acc) hnoL
            have h1 := ihf (C.critInterval V') (by rw [← hc]; exact hlt V' (List.mem_cons_self ..))
              V' rfl acc (fun U hU ↦ hnoL U (hrec.2 k hU))
            exact ⟨hrec.1.trans h1.1, fun j ↦ (h1.2 j).trans (hrec.2 j)⟩
        have hgo := hgo_eq _ _ _ hno
        have hfw := hfw_eq k hk1 hkm V s0 (fun U hU ↦ hno U (hgo.2 k hU))
        exact ⟨hgo.1.trans hfw.1, fun j ↦ (hfw.2 j).trans (hgo.2 j)⟩
      · rw [dite_eq_right h2]
        exact ⟨rfl, fun _ ↦ le_rfl⟩
  have hdown_eq : ∀ (k : ℕ) (hkm : k ≤ I.numProcs) (s0 : RealignState I),
      (∀ j, ∀ U ∈ (realignDown C k hkm s0).closedOn j, t ∉ U.toFinset) →
      (realignDown C k hkm s0).busy p t = s0.busy p t ∧
      ∀ j, s0.closedOn j ⊆ (realignDown C k hkm s0).closedOn j := by
    intro k
    induction k with
    | zero => intro _ s0 _; exact ⟨rfl, fun _ ↦ le_rfl⟩
    | succ k ihd =>
      intro hkm s0 hno
      simp only [realignDown] at hno ⊢
      have hrec := ihd (by omega) _ hno
      have hf := hfill_eq (k + 1) (Nat.succ_pos k) hkm (TimeInterval.full I.horizon) s0
        (fun U hU ↦ hno (k + 1) U (hrec.2 (k + 1) (by rw [finishProc_closedOn]; exact hU)))
      exact ⟨by rw [hrec.1, finishProc_busy, hf.1],
        fun j ↦ (hf.2 j).trans (by rw [← finishProc_closedOn]; exact hrec.2 j)⟩
  have hfinal := (hdown_eq I.numProcs le_rfl (RealignState.init C) hnot).1
  simpa only [realPattern, realign, RealignState.init_busy] using hfinal

attribute [nolint defsWithUnderscore]
  idleCount IsLowDensityBusy fillWhile foldValleys fill realignDown realign realPattern
  FillWhileVisits FillVisits RealignVisits IsRealignStep

end Papers.arxiv_2307_00949

end
