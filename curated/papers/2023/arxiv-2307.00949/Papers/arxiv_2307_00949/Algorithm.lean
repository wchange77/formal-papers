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

public import Papers.arxiv_2307_00949.Defs
public import Papers.arxiv_2307_00949.FlowFeasibility
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Interval

/-!
# The Parallel Left-to-Right (PLTR) Algorithm (`arXiv:2307.00949`)

Formalizes Algorithm 1 (`alg:pltr`, `main.tex:235–261`) — *Parallel Left-to-Right* (`PLTR`)
with subroutines `keepidle` and `keepbusy` — together with its loop invariants, final bound
tightness (`l_t = m_t`), **Theorem `theorem:feasibility`** (`main.tex:289–295`), and the
maximality witnesses needed by Lemma `lemma:critical` and Lemma `lemma:constellation`.

## Main definitions

- `ProcBounds`: lower/upper processor-count bounds `(l_t, m_t)` for
  *deadline-scheduling-with-processor-bounds*.
- `keepIdle`, `keepBusy`, `pltrProcLoop`, `pltrBounds`: Algorithm 1 (`alg:pltr`).
- `pltrSchedule`: feasible stair-property schedule `S_pltr` extracted from the final max flow.

## Main results

- `theorem_feasibility`: Theorem `theorem:feasibility` (`main.tex:289–295`).
- `pltrBounds_lo_eq_hi`: at termination `l_t = m_t = vol(t)` for every `t ∈ T`.
- `pltr_engagement_bounds`: maximality witness at every engagement of `S_pltr` (used by
  Lemma `lemma:critical` and Lemma `lemma:constellation`).
- `pltr_keepBusy_stop_bounds`: maximality witness at every busy-to-idle transition on
  processor `1` (used by Lemma `lemma:constellation`).
-/

public section

namespace Papers.arxiv_2307_00949

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Processor-Bound Updates and Subroutines (`alg:pltr`, `main.tex:235–261`) -/

/-- Lower and upper bounds `(l_t, m_t)` on the number of busy processors at each time slot
`t ∈ {0, ..., d}` (`main.tex:209–212`). -/
@[ext]
structure ProcBounds (d : ℕ) where
  /-- Lower bound `l_t` on busy processors at slot `t`. -/
  lo : Fin (d + 1) → ℕ
  /-- Upper bound `m_t` on busy processors at slot `t`. -/
  hi : Fin (d + 1) → ℕ

namespace ProcBounds

/-- Initial trivial bounds `l_t = 0`, `m_t = m` (`main.tex:238–239`). -/
def init {J : Type*} (I : Instance J) : ProcBounds I.horizon where
  lo _ := 0
  hi _ := I.numProcs

/-- Lower bound of `ProcBounds.init`. -/
theorem init_lo {J : Type*} (I : Instance J) (s : Fin (I.horizon + 1)) :
    (init I).lo s = 0 := by rfl

/-- Upper bound of `ProcBounds.init`. -/
theorem init_hi {J : Type*} (I : Instance J) (s : Fin (I.horizon + 1)) :
    (init I).hi s = I.numProcs := by rfl

/-- Sets `m_{t''} ← k - 1` for all `t'' ∈ [t, t')` (`main.tex:251`). -/
def setIdle {d : ℕ} (b : ProcBounds d) (k t t' : ℕ) : ProcBounds d where
  lo := b.lo
  hi s := if t ≤ s.val ∧ s.val < t' then k - 1 else b.hi s

/-- Lower bound of `setIdle`. -/
theorem setIdle_lo {d : ℕ} (b : ProcBounds d) (k t t' : ℕ) (s : Fin (d + 1)) :
    (b.setIdle k t t').lo s = b.lo s := by rfl

/-- Upper bound of `setIdle`. -/
theorem setIdle_hi {d : ℕ} (b : ProcBounds d) (k t t' : ℕ) (s : Fin (d + 1)) :
    (b.setIdle k t t').hi s = if t ≤ s.val ∧ s.val < t' then k - 1 else b.hi s := by rfl

/-- Sets `l_{t''} ← max k (l_{t''})` for all `t'' ∈ [t, t')` (`main.tex:257`). -/
def setBusy {d : ℕ} (b : ProcBounds d) (k t t' : ℕ) : ProcBounds d where
  lo s := if t ≤ s.val ∧ s.val < t' then max k (b.lo s) else b.lo s
  hi := b.hi

/-- Lower bound of `setBusy`. -/
theorem setBusy_lo {d : ℕ} (b : ProcBounds d) (k t t' : ℕ) (s : Fin (d + 1)) :
    (b.setBusy k t t').lo s = if t ≤ s.val ∧ s.val < t' then max k (b.lo s) else b.lo s := by rfl

/-- Upper bound of `setBusy`. -/
theorem setBusy_hi {d : ℕ} (b : ProcBounds d) (k t t' : ℕ) (s : Fin (d + 1)) :
    (b.setBusy k t t').hi s = b.hi s := by rfl

/-- Tightening order on processor bounds: `b₁ ≤ b₂` means `b₁` is at least as loose as `b₂`,
i.e., `b₁.lo ≤ b₂.lo` and `b₂.hi ≤ b₁.hi`. -/
def Tightens {d : ℕ} (b₁ b₂ : ProcBounds d) : Prop :=
  ∀ s, b₁.lo s ≤ b₂.lo s ∧ b₂.hi s ≤ b₁.hi s

/-- Reflexivity of `Tightens`. -/
theorem Tightens.refl {d : ℕ} (b : ProcBounds d) : b.Tightens b :=
  fun _ ↦ ⟨le_rfl, le_rfl⟩

/-- Transitivity of `Tightens`. -/
theorem Tightens.trans {d : ℕ} {b₁ b₂ b₃ : ProcBounds d}
    (h₁ : b₁.Tightens b₂) (h₂ : b₂.Tightens b₃) : b₁.Tightens b₃ :=
  fun s ↦ ⟨le_trans (h₁ s).1 (h₂ s).1, le_trans (h₂ s).2 (h₁ s).2⟩

/-- Pointwise bounds extracted from `Tightens`. -/
theorem Tightens.bounds {d : ℕ} {b₁ b₂ : ProcBounds d} (h : b₁.Tightens b₂)
    (s : Fin (d + 1)) : b₁.lo s ≤ b₂.lo s ∧ b₂.hi s ≤ b₁.hi s :=
  h s

/-- `setIdle b k t t = b`. -/
theorem setIdle_self {d : ℕ} (b : ProcBounds d) (k t : ℕ) :
    b.setIdle k t t = b := by
  cases b
  ext s
  · rfl
  · simp only [setIdle]
    split_ifs with h
    · omega
    · rfl

/-- `setBusy b k t t = b`. -/
theorem setBusy_self {d : ℕ} (b : ProcBounds d) (k t : ℕ) :
    b.setBusy k t t = b := by
  cases b
  ext s
  · simp only [setBusy]
    split_ifs with h
    · omega
    · rfl
  · rfl

end ProcBounds

/-- Maximal endpoint `t' ∈ [t, d + 1]` for `keepidle(k, t)` such that setting `m_{t''} = k - 1`
on `[t, t')` preserves feasibility (`main.tex:248–253`). -/
noncomputable def keepIdleEnd {J : Type*} (I : Instance J) (b : ProcBounds I.horizon)
    (k t : ℕ) : ℕ := by
  classical
  let valid : Finset ℕ :=
    (Finset.Icc t (I.horizon + 1)).filter fun t' ↦
      Schedule.BoundedInstanceFeasible I (b.setIdle k t t').lo (b.setIdle k t t').hi
  exact if h : valid.Nonempty then valid.max' h else t

/-- Subroutine `keepidle(k, t)` (`main.tex:248–253`): updates `m` on `[t, t')` to `k - 1` and
returns `(b', t')`. -/
noncomputable def keepIdle {J : Type*} (I : Instance J) (b : ProcBounds I.horizon)
    (k t : ℕ) : ProcBounds I.horizon × ℕ :=
  let t' := keepIdleEnd I b k t
  (b.setIdle k t t', t')

/-- Unfolding equation for `keepIdle`. -/
theorem keepIdle_eq {J : Type*} (I : Instance J) (b : ProcBounds I.horizon) (k t : ℕ) :
    keepIdle I b k t = (b.setIdle k t (keepIdleEnd I b k t), keepIdleEnd I b k t) := by rfl

/-- Maximal endpoint `t' ∈ [t, d + 1]` for `keepbusy(k, t)` such that setting
`l_{t''} = max k l_{t''}` on `[t, t')` preserves feasibility (`main.tex:254–259`). -/
noncomputable def keepBusyEnd {J : Type*} (I : Instance J) (b : ProcBounds I.horizon)
    (k t : ℕ) : ℕ := by
  classical
  let valid : Finset ℕ :=
    (Finset.Icc t (I.horizon + 1)).filter fun t' ↦
      Schedule.BoundedInstanceFeasible I (b.setBusy k t t').lo (b.setBusy k t t').hi
  exact if h : valid.Nonempty then valid.max' h else t

/-- Subroutine `keepbusy(k, t)` (`main.tex:254–259`): updates `l` on `[t, t')` to `max k l` and
returns `(b', t')`. -/
noncomputable def keepBusy {J : Type*} (I : Instance J) (b : ProcBounds I.horizon)
    (k t : ℕ) : ProcBounds I.horizon × ℕ :=
  let t' := keepBusyEnd I b k t
  (b.setBusy k t t', t')

/-- Unfolding equation for `keepBusy`. -/
theorem keepBusy_eq {J : Type*} (I : Instance J) (b : ProcBounds I.horizon) (k t : ℕ) :
    keepBusy I b k t = (b.setBusy k t (keepBusyEnd I b k t), keepBusyEnd I b k t) := by rfl

/-- Inner `while t ≤ d` loop of Algorithm 1 for processor `k` (`main.tex:241–245`). -/
noncomputable def pltrProcLoop {J : Type*} (I : Instance J) (k : ℕ) :
    ProcBounds I.horizon → ℕ → ProcBounds I.horizon :=
  fun b t ↦
    if t ≤ I.horizon then
      let res1 := keepIdle I b k t
      if res1.2 ≤ I.horizon then
        let res2 := keepBusy I res1.1 k res1.2
        if t < res2.2 then
          pltrProcLoop I k res2.1 res2.2
        else
          res2.1
      else
        res1.1
    else
      b
termination_by _ t => I.horizon + 1 - t
decreasing_by
  dsimp only [res1, res2] at *
  omega

/-- One-step unfolding equation for `pltrProcLoop`. -/
theorem pltrProcLoop_unfold {J : Type*} (I : Instance J) (k : ℕ)
    (b : ProcBounds I.horizon) (t : ℕ) :
    pltrProcLoop I k b t =
      if t ≤ I.horizon then
        let res1 := keepIdle I b k t
        if res1.2 ≤ I.horizon then
          let res2 := keepBusy I res1.1 k res1.2
          if t < res2.2 then pltrProcLoop I k res2.1 res2.2 else res2.1
        else res1.1
      else b := by
  exact pltrProcLoop.eq_1 I k b t

/-- Outer `for k ← m to 1` loop of Algorithm 1 (`main.tex:240–246`). -/
noncomputable def pltrBoundsDown {J : Type*} (I : Instance J) :
    ProcBounds I.horizon → ℕ → ProcBounds I.horizon
  | b, 0 => b
  | b, k + 1 => pltrBoundsDown I (pltrProcLoop I (k + 1) b 0) k

/-- Base equation for `pltrBoundsDown`. -/
theorem pltrBoundsDown_zero {J : Type*} (I : Instance J) (b : ProcBounds I.horizon) :
    pltrBoundsDown I b 0 = b := by rfl

/-- Step equation for `pltrBoundsDown`. -/
theorem pltrBoundsDown_succ {J : Type*} (I : Instance J) (b : ProcBounds I.horizon) (k : ℕ) :
    pltrBoundsDown I b (k + 1) = pltrBoundsDown I (pltrProcLoop I (k + 1) b 0) k := by rfl

/-- Final tight processor bounds `(l_t, m_t)` produced by Algorithm 1 (`alg:pltr`,
`main.tex:235–261`). -/
noncomputable def pltrBounds {J : Type*} (I : Instance J) : ProcBounds I.horizon :=
  pltrBoundsDown I (ProcBounds.init I) I.numProcs

/-- Unfolding equation for `pltrBounds`. -/
theorem pltrBounds_eq {J : Type*} (I : Instance J) :
    pltrBounds I = pltrBoundsDown I (ProcBounds.init I) I.numProcs := by rfl

/-! ### Loop Invariants of PLTR -/

/-- Invariant holding immediately before processing processor `k` (`main.tex:240`): every slot
`s` either has already been finalized at `l_s = m_s > k` or still has `l_s = 0, m_s = k`. -/
structure PreProcInv {J : Type*} (I : Instance J) (b : ProcBounds I.horizon) (k : ℕ) : Prop where
  /-- Current bounds admit a feasible bounded schedule. -/
  feasible : Schedule.BoundedInstanceFeasible I b.lo b.hi
  /-- Lower bounds never exceed upper bounds. -/
  lo_le_hi : ∀ s, b.lo s ≤ b.hi s
  /-- Upper bounds never exceed `m`. -/
  hi_le_m : ∀ s, b.hi s ≤ I.numProcs
  /-- Dichotomy on every time slot `s`. -/
  split : ∀ s, (b.lo s = b.hi s ∧ k < b.lo s) ∨ (b.lo s = 0 ∧ b.hi s = k)

/-- Invariant holding at cursor `t ≤ d + 1` during `pltrProcLoop` for processor `k ≥ 1`. -/
structure MidProcInv {J : Type*} (I : Instance J) (b : ProcBounds I.horizon) (k t : ℕ) : Prop where
  /-- Current bounds admit a feasible bounded schedule. -/
  feasible : Schedule.BoundedInstanceFeasible I b.lo b.hi
  /-- Lower bounds never exceed upper bounds. -/
  lo_le_hi : ∀ s, b.lo s ≤ b.hi s
  /-- Upper bounds never exceed `m`. -/
  hi_le_m : ∀ s, b.hi s ≤ I.numProcs
  /-- Cursor lies within `[0, d + 1]`. -/
  t_le : t ≤ I.horizon + 1
  /-- Slots strictly before `t` have been decided for processor `k`. -/
  before_t : ∀ s : Fin (I.horizon + 1), s.val < t →
    (b.lo s = b.hi s ∧ k ≤ b.lo s) ∨ (b.lo s = 0 ∧ b.hi s = k - 1)
  /-- Slots from `t` onward still satisfy the pre-processor dichotomy. -/
  from_t : ∀ s : Fin (I.horizon + 1), t ≤ s.val →
    (b.lo s = b.hi s ∧ k < b.lo s) ∨ (b.lo s = 0 ∧ b.hi s = k)

/-- Maximality specification of `keepIdleEnd`. -/
theorem keepIdleEnd_spec {J : Type*} (I : Instance J) {b : ProcBounds I.horizon}
    {k t : ℕ} (ht : t ≤ I.horizon + 1)
    (hfeas : Schedule.BoundedInstanceFeasible I b.lo b.hi) :
    let t' := keepIdleEnd I b k t
    t ≤ t' ∧ t' ≤ I.horizon + 1 ∧
      Schedule.BoundedInstanceFeasible I (b.setIdle k t t').lo (b.setIdle k t t').hi ∧
      (∀ t'' : ℕ, t' < t'' → t'' ≤ I.horizon + 1 →
        ¬ Schedule.BoundedInstanceFeasible I (b.setIdle k t t'').lo (b.setIdle k t t'').hi) := by
  classical
  let valid : Finset ℕ :=
    (Finset.Icc t (I.horizon + 1)).filter fun t' ↦
      Schedule.BoundedInstanceFeasible I (b.setIdle k t t').lo (b.setIdle k t t').hi
  have ht_mem : t ∈ valid := by
    simp only [valid, Finset.mem_filter, Finset.mem_Icc, ProcBounds.setIdle_self]
    exact ⟨⟨le_rfl, ht⟩, hfeas⟩
  have hne : valid.Nonempty := ⟨t, ht_mem⟩
  have heq : keepIdleEnd I b k t = valid.max' hne := by
    simp only [keepIdleEnd]
    exact dite_eq_left hne
  rw [heq]
  have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem valid hne)
  have hIcc := Finset.mem_Icc.mp hmax_mem.1
  refine ⟨hIcc.1, hIcc.2, hmax_mem.2, fun t'' hgt hle hft'' ↦ ?_⟩
  have ht''_mem : t'' ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hft''⟩
  have hle_max := Finset.le_max' valid t'' ht''_mem
  omega

/-- Maximality specification of `keepBusyEnd`. -/
theorem keepBusyEnd_spec {J : Type*} (I : Instance J) {b : ProcBounds I.horizon}
    {k t : ℕ} (ht : t ≤ I.horizon + 1)
    (hfeas : Schedule.BoundedInstanceFeasible I b.lo b.hi) :
    let t' := keepBusyEnd I b k t
    t ≤ t' ∧ t' ≤ I.horizon + 1 ∧
      Schedule.BoundedInstanceFeasible I (b.setBusy k t t').lo (b.setBusy k t t').hi ∧
      (∀ t'' : ℕ, t' < t'' → t'' ≤ I.horizon + 1 →
        ¬ Schedule.BoundedInstanceFeasible I (b.setBusy k t t'').lo (b.setBusy k t t'').hi) := by
  classical
  let valid : Finset ℕ :=
    (Finset.Icc t (I.horizon + 1)).filter fun t' ↦
      Schedule.BoundedInstanceFeasible I (b.setBusy k t t').lo (b.setBusy k t t').hi
  have ht_mem : t ∈ valid := by
    simp only [valid, Finset.mem_filter, Finset.mem_Icc, ProcBounds.setBusy_self]
    exact ⟨⟨le_rfl, ht⟩, hfeas⟩
  have hne : valid.Nonempty := ⟨t, ht_mem⟩
  have heq : keepBusyEnd I b k t = valid.max' hne := by
    simp only [keepBusyEnd]
    exact dite_eq_left hne
  rw [heq]
  have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem valid hne)
  have hIcc := Finset.mem_Icc.mp hmax_mem.1
  refine ⟨hIcc.1, hIcc.2, hmax_mem.2, fun t'' hgt hle hft'' ↦ ?_⟩
  have ht''_mem : t'' ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hft''⟩
  have hle_max := Finset.le_max' valid t'' ht''_mem
  omega

private theorem setIdle_tightens_of_mid {J : Type*} {I : Instance J} {b : ProcBounds I.horizon}
    {k t t1 : ℕ} (hinv : MidProcInv I b k t) :
    b.Tightens (b.setIdle k t t1) := by
  intro s
  refine ⟨le_rfl, ?_⟩
  simp only [ProcBounds.setIdle]
  split_ifs with hs
  · rcases hinv.from_t s hs.1 with ⟨h1, h2⟩ | ⟨_, h2⟩ <;> omega
  · exact le_rfl

private theorem setBusy_tightens {d : ℕ} (b : ProcBounds d) (k t t2 : ℕ) :
    b.Tightens (b.setBusy k t t2) := by
  intro s
  refine ⟨?_, le_rfl⟩
  simp only [ProcBounds.setBusy]
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- One iteration of `keepIdle` followed by `keepBusy` preserves `MidProcInv` and advances `t`. -/
theorem step_mid_inv {J : Type*} (I : Instance J) {b : ProcBounds I.horizon}
    {k t : ℕ} (hk : 1 ≤ k) (ht : t ≤ I.horizon)
    (hinv : MidProcInv I b k t) :
    let res1 := keepIdle I b k t
    (t ≤ res1.2 ∧ res1.2 ≤ I.horizon + 1 ∧ b.Tightens res1.1 ∧ MidProcInv I res1.1 k res1.2) ∧
    (res1.2 ≤ I.horizon →
      let res2 := keepBusy I res1.1 k res1.2
      res1.2 < res2.2 ∧ res2.2 ≤ I.horizon + 1 ∧ res1.1.Tightens res2.1 ∧
        MidProcInv I res2.1 k res2.2) := by
  have hk1 := keepIdleEnd_spec I (k := k) (t := t) (by omega) hinv.feasible
  set t1 := keepIdleEnd I b k t
  set b1 := b.setIdle k t t1
  have hmid1 : MidProcInv I b1 k t1 := by
    obtain ⟨S1, hS1⟩ := (Schedule.boundedInstanceFeasible_iff I b1.lo b1.hi).mp hk1.2.2.1
    refine ⟨hk1.2.2.1, ?_, ?_, hk1.2.1, ?_, ?_⟩
    · intro s
      exact le_trans (hS1.bounds s).1 (hS1.bounds s).2
    · intro s
      exact le_trans (setIdle_tightens_of_mid hinv s).2 (hinv.hi_le_m s)
    · intro s hs
      by_cases hst : s.val < t
      · have hlo : b1.lo s = b.lo s := rfl
        have hhi : b1.hi s = b.hi s := by simp [b1, ProcBounds.setIdle]; omega
        rw [hlo, hhi]
        exact hinv.before_t s hst
      · have hge : t ≤ s.val := by omega
        have hhi : b1.hi s = k - 1 := by simp [b1, ProcBounds.setIdle, hge, hs]
        have hlo_le : b1.lo s ≤ k - 1 := hhi ▸ le_trans (hS1.bounds s).1 (hS1.bounds s).2
        rcases hinv.from_t s hge with ⟨_, hgt⟩ | ⟨h0, _⟩
        · change b.lo s ≤ k - 1 at hlo_le
          omega
        · exact Or.inr ⟨h0, hhi⟩
    · intro s hs
      have hlo : b1.lo s = b.lo s := rfl
      have hhi : b1.hi s = b.hi s := by simp [b1, ProcBounds.setIdle]; omega
      rw [hlo, hhi]
      exact hinv.from_t s (by omega)
  refine ⟨⟨hk1.1, hk1.2.1, setIdle_tightens_of_mid hinv, hmid1⟩, ?_⟩
  intro ht1
  have ht1' : t1 ≤ I.horizon := ht1
  have hk2 := keepBusyEnd_spec I (k := k) (t := t1) (by omega) hk1.2.2.1
  set t2 := keepBusyEnd I b1 k t1
  set b2 := b1.setBusy k t1 t2
  -- Show strict progress t1 < t2: since t1 + 1 is infeasible for keepIdle, every schedule for b1
  -- has busyCount t1 ≥ k.
  have ht1_lt_t2 : t1 < t2 := by
    have hinfeas := hk1.2.2.2 (t1 + 1) (Nat.lt_succ_self t1) (by omega)
    have hfeas_succ : Schedule.BoundedInstanceFeasible I
        (b1.setBusy k t1 (t1 + 1)).lo (b1.setBusy k t1 (t1 + 1)).hi := by
      obtain ⟨S1, hS1⟩ := (Schedule.boundedInstanceFeasible_iff I b1.lo b1.hi).mp hk1.2.2.1
      rw [Schedule.boundedInstanceFeasible_iff]
      refine ⟨S1, hS1.feasible, fun s ↦ ?_⟩
      simp only [ProcBounds.setBusy]
      refine ⟨?_, (hS1.bounds s).2⟩
      split_ifs with hs
      · have hs_eq : s.val = t1 := by omega
        apply max_le _ (hS1.bounds s).1
        by_contra hlt
        push Not at hlt
        -- If busyCount S1 s ≤ k - 1, then S1 is feasible for setIdle b k t (t1 + 1)!
        apply hinfeas
        rw [Schedule.boundedInstanceFeasible_iff]
        refine ⟨S1, hS1.feasible, fun r ↦ ?_⟩
        refine ⟨(hS1.bounds r).1, ?_⟩
        simp only [ProcBounds.setIdle]
        split_ifs with hr
        · by_cases hrt1 : r.val < t1
          · have h1 := (hS1.bounds r).2
            simp only [b1, ProcBounds.setIdle, hr.1, hrt1, and_self, ↓reduceIte] at h1
            exact h1
          · have hreq : r = s := Fin.ext (by omega)
            rw [hreq]
            omega
        · have h1 := (hS1.bounds r).2
          have hnot : ¬ (t ≤ r.val ∧ r.val < t1) := fun h ↦ hr ⟨h.1, by omega⟩
          simp only [b1, ProcBounds.setIdle, hnot, ↓reduceIte] at h1
          exact h1
      · exact (hS1.bounds s).1
    by_contra hnot_lt
    have hle : t2 ≤ t1 := by omega
    have heq : t2 = t1 := le_antisymm hle hk2.1
    exact hk2.2.2.2 (t1 + 1) (by omega) (by omega) hfeas_succ
  have hmid2 : MidProcInv I b2 k t2 := by
    obtain ⟨S2, hS2⟩ := (Schedule.boundedInstanceFeasible_iff I b2.lo b2.hi).mp hk2.2.2.1
    refine ⟨hk2.2.2.1, ?_, ?_, hk2.2.1, ?_, ?_⟩
    · intro s
      exact le_trans (hS2.bounds s).1 (hS2.bounds s).2
    · intro s
      exact hmid1.hi_le_m s
    · intro s hs
      by_cases hst1 : s.val < t1
      · have hlo : b2.lo s = b1.lo s := by simp [b2, ProcBounds.setBusy]; omega
        have hhi : b2.hi s = b1.hi s := rfl
        rw [hlo, hhi]
        exact hmid1.before_t s hst1
      · have hge : t1 ≤ s.val := by omega
        have hlo : b2.lo s = max k (b1.lo s) := by simp [b2, ProcBounds.setBusy, hge, hs]
        have hhi : b2.hi s = b1.hi s := rfl
        left
        rcases hmid1.from_t s hge with ⟨heq, hgt⟩ | ⟨h0, heqk⟩
        · rw [hlo, hhi, max_eq_right (le_of_lt hgt)]
          exact ⟨heq, le_of_lt hgt⟩
        · rw [hlo, hhi, h0, heqk, max_eq_left (Nat.zero_le k)]
          exact ⟨rfl, le_rfl⟩
    · intro s hs
      have hlo : b2.lo s = b1.lo s := by simp [b2, ProcBounds.setBusy]; omega
      have hhi : b2.hi s = b1.hi s := rfl
      rw [hlo, hhi]
      exact hmid1.from_t s (by omega)
  exact ⟨ht1_lt_t2, hk2.2.1, setBusy_tightens b1 k t1 t2, hmid2⟩

/-- `pltrProcLoop` preserves `MidProcInv`, tightens bounds, and exits with `PreProcInv` for
`k - 1`. -/
theorem pltrProcLoop_spec {J : Type*} (I : Instance J) {k : ℕ}
    (hk : 1 ≤ k) :
    ∀ (t : ℕ) (b : ProcBounds I.horizon), MidProcInv I b k t →
      b.Tightens (pltrProcLoop I k b t) ∧
      PreProcInv I (pltrProcLoop I k b t) (k - 1) := by
  intro t
  induction hrem : I.horizon + 1 - t using Nat.strongRecOn generalizing t with
  | ind rem ih =>
    intro b hinv
    rw [pltrProcLoop.eq_1]
    by_cases ht : t ≤ I.horizon
    · rw [ite_eq_left ht]
      have hstep := step_mid_inv I hk ht hinv
      set res1 := keepIdle I b k t
      by_cases ht1 : res1.2 ≤ I.horizon
      · rw [ite_eq_left ht1]
        have hstep2 := hstep.2 ht1
        set res2 := keepBusy I res1.1 k res1.2
        have hprog : t < res2.2 := lt_of_le_of_lt hstep.1.1 hstep2.1
        rw [ite_eq_left hprog]
        have hrec := ih (I.horizon + 1 - res2.2) (by omega) res2.2 rfl res2.1 hstep2.2.2.2
        exact ⟨(hstep.1.2.2.1.trans hstep2.2.2.1).trans hrec.1, hrec.2⟩
      · rw [ite_eq_right ht1]
        have ht1_eq : res1.2 = I.horizon + 1 := by have := hstep.1.2.1; omega
        refine ⟨hstep.1.2.2.1, ?_⟩
        have hm1 := hstep.1.2.2.2
        refine ⟨hm1.feasible, hm1.lo_le_hi, hm1.hi_le_m, fun s ↦ ?_⟩
        rcases hm1.before_t s (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨h1, h2⟩
    · rw [ite_eq_right ht]
      have ht_eq : t = I.horizon + 1 := by have := hinv.t_le; omega
      refine ⟨ProcBounds.Tightens.refl b, hinv.feasible, hinv.lo_le_hi, hinv.hi_le_m, fun s ↦ ?_⟩
      rcases hinv.before_t s (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr ⟨h1, h2⟩

/-- Converts `PreProcInv` at processor `k` into `MidProcInv` at cursor `t = 0`. -/
theorem preProcInv_to_midProcInv {J : Type*} {I : Instance J} {b : ProcBounds I.horizon}
    {k : ℕ} (h : PreProcInv I b k) : MidProcInv I b k 0 :=
  ⟨h.feasible, h.lo_le_hi, h.hi_le_m, Nat.zero_le _, fun _ hs ↦ absurd hs (Nat.not_lt_zero _),
    fun s _ ↦ h.split s⟩

/-- `pltrBoundsDown` tightens bounds and preserves `PreProcInv` down to `k = 0`. -/
theorem pltrBoundsDown_spec {J : Type*} (I : Instance J) :
    ∀ k : ℕ, k ≤ I.numProcs → ∀ b : ProcBounds I.horizon, PreProcInv I b k →
      b.Tightens (pltrBoundsDown I b k) ∧ PreProcInv I (pltrBoundsDown I b k) 0 := by
  intro k
  induction k with
  | zero =>
    intro _ b h
    exact ⟨ProcBounds.Tightens.refl b, h⟩
  | succ k ih =>
    intro hkm b h
    simp only [pltrBoundsDown]
    have hloop := pltrProcLoop_spec I (Nat.succ_pos k) 0 b (preProcInv_to_midProcInv h)
    have hrec := ih (by omega) (pltrProcLoop I (k + 1) b 0) hloop.2
    exact ⟨hloop.1.trans hrec.1, hrec.2⟩

/-- Initial bounds satisfy `PreProcInv I (ProcBounds.init I) I.numProcs` whenever `I` is feasible.
-/
theorem preProcInv_init {J : Type*} (I : Instance J)
    (hfeas : Schedule.InstanceFeasible I) :
    PreProcInv I (ProcBounds.init I) I.numProcs := by
  obtain ⟨S, hS⟩ := (Schedule.instanceFeasible_iff I).mp hfeas
  refine ⟨?_, fun _ ↦ Nat.zero_le _, fun _ ↦ le_rfl, fun _ ↦ Or.inr ⟨rfl, rfl⟩⟩
  rw [Schedule.boundedInstanceFeasible_iff]
  exact ⟨S, hS, fun t ↦ ⟨Nat.zero_le _, busyCount_le S.busyPattern t⟩⟩

/-- Final bounds of `PLTR` satisfy `l_t = m_t ≤ m` and are feasible. -/
theorem pltrBounds_spec {J : Type*} (I : Instance J) (hfeas : Schedule.InstanceFeasible I) :
    Schedule.BoundedInstanceFeasible I (pltrBounds I).lo (pltrBounds I).hi ∧
      (∀ t, (pltrBounds I).lo t = (pltrBounds I).hi t) ∧
      (∀ t, (pltrBounds I).hi t ≤ I.numProcs) := by
  have h := (pltrBoundsDown_spec I I.numProcs le_rfl (ProcBounds.init I)
    (preProcInv_init I hfeas)).2
  refine ⟨h.feasible, fun t ↦ ?_, h.hi_le_m⟩
  simp only [pltrBounds]
  rcases h.split t with ⟨heq, _⟩ | ⟨h0, h0'⟩
  · exact heq
  · rw [h0, h0']

/-! ### Constructing `S_pltr` and Theorem `theorem:feasibility` (`main.tex:289–295`) -/

/-- The schedule `S_pltr` constructed by `PLTR` from a maximum flow of the final tight bounds
`(pltrBounds I)` via Lemma `lemma:flow_feasibility` (`main.tex:232–233`). -/
noncomputable def pltrSchedule {J : Type*} [Fintype J] (I : Instance J) : Schedule I := by
  classical
  let b := pltrBounds I
  exact if h : ∃ f : (schedFlowNetwork I b.lo b.hi).Flow,
      f.IsMaxFlow ∧ f.value = (I.totalProcVol : ℤ) then
    scheduleOfFlow I (Classical.choose h)
  else
    { assign := fun _ _ ↦ none }

/-- **Theorem `theorem:feasibility`** (`main.tex:289–295`): given a feasible problem instance,
algorithm `PLTR` constructs a feasible schedule `S_pltr` (which additionally satisfies the
stair property and attains `busyCount = (pltrBounds I).lo = (pltrBounds I).hi` at every slot). -/
theorem theorem_feasibility {J : Type*} [Fintype J] (I : Instance J)
    (hfeas : Schedule.InstanceFeasible I) :
    (pltrSchedule I).IsFeasible ∧
      HasStairProperty (pltrSchedule I).busyPattern ∧
      ∀ t, busyCount (pltrSchedule I).busyPattern t = (pltrBounds I).lo t := by
  classical
  have hspec := pltrBounds_spec I hfeas
  let b := pltrBounds I
  have hlo_le_hi : ∀ t, b.lo t ≤ b.hi t := fun t ↦ le_of_eq (hspec.2.1 t)
  have hhi_le_m : ∀ t, b.hi t ≤ I.numProcs := hspec.2.2
  have hsum : ∑ t : Fin (I.horizon + 1), b.lo t ≤ I.totalProcVol := by
    obtain ⟨S, hS⟩ := (Schedule.boundedInstanceFeasible_iff I b.lo b.hi).mp hspec.1
    have h1 : ∑ t : Fin (I.horizon + 1), b.lo t ≤ ∑ t, busyCount S.busyPattern t :=
      Finset.sum_le_sum fun t _ ↦ (hS.bounds t).1
    rw [← hS.feasible.vol_eq_sum_busyCount, hS.feasible.vol_univ] at h1
    exact h1
  have hex : ∃ f : (schedFlowNetwork I b.lo b.hi).Flow,
      f.IsMaxFlow ∧ f.value = (I.totalProcVol : ℤ) :=
    (lemma_flow_feasibility I hlo_le_hi hhi_le_m hsum).mp hspec.1
  have hsched_eq : pltrSchedule I = scheduleOfFlow I (Classical.choose hex) := by
    simp only [pltrSchedule]
    exact dite_eq_left hex
  rw [hsched_eq]
  have hf_spec := Classical.choose_spec hex
  have hsf := scheduleOfFlow_isBoundedFeasible_and_stair I hlo_le_hi hhi_le_m hsum hf_spec.2
  refine ⟨hsf.1.feasible, hsf.2, fun t ↦ ?_⟩
  have hbnd := hsf.1.bounds t
  have heq : b.lo t = b.hi t := hspec.2.1 t
  change busyCount (scheduleOfFlow I (Classical.choose hex)).busyPattern t = b.lo t
  omega

/-! ### Maximality Witnesses for `Structure` and `Approximation` -/

private theorem pltrProcLoop_engagement_witness {J : Type*} (I : Instance J) {k : ℕ}
    (hk : 1 ≤ k) :
    ∀ (t : ℕ) (b : ProcBounds I.horizon), MidProcInv I b k t →
      ∀ t0 : Fin (I.horizon + 1), t ≤ t0.val →
        (pltrProcLoop I k b t).lo t0 = k →
        (∀ hpos : 0 < t0.val,
          (pltrProcLoop I k b t).hi ⟨t0.val - 1, by omega⟩ = k - 1) →
        ∃ b1 : ProcBounds I.horizon,
          b1.Tightens (pltrProcLoop I k b t) ∧
          MidProcInv I b1 k t0.val ∧
          b1.lo t0 = 0 ∧ b1.hi t0 = k ∧
          ¬ Schedule.BoundedInstanceFeasible I b1.lo (Function.update b1.hi t0 (k - 1)) := by
  intro t
  induction hrem : I.horizon + 1 - t using Nat.strongRecOn generalizing t with
  | ind rem ih =>
    intro b hinv t0 ht0_ge hlo_eq hprev_idle
    rw [pltrProcLoop.eq_1] at hlo_eq hprev_idle ⊢
    have ht : t ≤ I.horizon := by omega
    rw [ite_eq_left ht] at hlo_eq hprev_idle ⊢
    have hstep := step_mid_inv I hk ht hinv
    set res1 := keepIdle I b k t
    have hres1_snd : res1.2 = keepIdleEnd I b k t := rfl
    by_cases ht1 : res1.2 ≤ I.horizon
    · rw [ite_eq_left ht1] at hlo_eq hprev_idle ⊢
      have hstep2 := hstep.2 ht1
      set res2 := keepBusy I res1.1 k res1.2
      have hres2_snd : res2.2 = keepBusyEnd I res1.1 k res1.2 := rfl
      have hprog : t < res2.2 := lt_of_le_of_lt hstep.1.1 hstep2.1
      rw [ite_eq_left hprog] at hlo_eq hprev_idle ⊢
      have hrec_spec := pltrProcLoop_spec I hk res2.2 res2.1 hstep2.2.2.2
      have htight_all : res1.1.Tightens (pltrProcLoop I k res2.1 res2.2) :=
        hstep2.2.2.1.trans hrec_spec.1
      by_cases hlt1 : t0.val < res1.2
      · have hhi1 : res1.1.hi t0 = k - 1 := by
          simp only [res1, keepIdle, ProcBounds.setIdle]
          split_ifs <;> omega
        have hle := htight_all t0
        have hlo_le_hi := hrec_spec.2.lo_le_hi t0
        omega
      · by_cases heq1 : t0.val = res1.2
        · have hlo1 : res1.1.lo t0 = 0 ∧ res1.1.hi t0 = k := by
            rcases hstep.1.2.2.2.from_t t0 (by omega) with ⟨_, hgt⟩ | hpair
            · have := (htight_all t0).1
              omega
            · exact hpair
          refine ⟨res1.1, htight_all, heq1 ▸ hstep.1.2.2.2, hlo1.1, hlo1.2, ?_⟩
          have hk1 := keepIdleEnd_spec I (k := k) (t := t) (by omega) hinv.feasible
          have hinfeas := hk1.2.2.2 (res1.2 + 1) (Nat.lt_succ_self res1.2) (by omega)
          have hupd_eq : Function.update res1.1.hi t0 (k - 1) =
              (b.setIdle k t (res1.2 + 1)).hi := by
            ext s
            by_cases hst0 : s = t0
            · subst hst0
              simp only [Function.update_self, ProcBounds.setIdle]
              split_ifs <;> omega
            · simp only [Function.update_of_ne hst0, res1, keepIdle, ProcBounds.setIdle]
              have hsne : s.val ≠ res1.2 := fun h ↦ hst0 (Fin.ext (by omega))
              split_ifs <;> first | rfl | omega
          rw [hupd_eq]
          exact hinfeas
        · by_cases hlt2 : t0.val < res2.2
          · have hpos : 0 < t0.val := by omega
            have hhi_prev := hprev_idle hpos
            have hlo_prev : k ≤ res2.1.lo ⟨t0.val - 1, by omega⟩ := by
              simp only [res2, keepBusy, ProcBounds.setBusy]
              split_ifs
              · exact le_max_left _ _
              · omega
            have hle := (hrec_spec.1 ⟨t0.val - 1, by omega⟩).1
            have hlo_le_hi := hrec_spec.2.lo_le_hi ⟨t0.val - 1, by omega⟩
            omega
          · exact ih (I.horizon + 1 - res2.2) (by omega) res2.2 rfl res2.1 hstep2.2.2.2
              t0 (by omega) hlo_eq hprev_idle
    · rw [ite_eq_right ht1] at hlo_eq hprev_idle ⊢
      have ht1_eq : res1.2 = I.horizon + 1 := by have := hstep.1.2.1; omega
      have hhi1 : res1.1.hi t0 = k - 1 := by
        simp only [res1, keepIdle, ProcBounds.setIdle]
        split_ifs <;> omega
      have hlo_le := hstep.1.2.2.2.lo_le_hi t0
      omega

/-- **Engagement maximality witness** (`main.tex:370–384`): if `t0` is an engagement of its
topmost busy processor `k' = busyCount (pltrSchedule I).busyPattern t0 ≥ 1` (equivalently
`t0 = 0` or `vol(t0 - 1) < k'`), then there exists a feasible `ProcBounds` state `b1` looser than
`pltrBounds I` with `b1.lo t0 = 0`, `b1.hi t0 = k'`, `∀ s, k' - 1 ≤ b1.hi s`,
`∀ s ≥ t0, k' ≤ b1.hi s`, and decreasing `b1.hi t0` to `k' - 1` is infeasible. -/
theorem pltr_engagement_bounds {J : Type*} [Fintype J] (I : Instance J)
    (hfeas : Schedule.InstanceFeasible I) {t0 : Fin (I.horizon + 1)}
    (hk'_pos : 1 ≤ busyCount (pltrSchedule I).busyPattern t0)
    (heng : ∀ hpos : 0 < t0.val,
      busyCount (pltrSchedule I).busyPattern ⟨t0.val - 1, by omega⟩ <
        busyCount (pltrSchedule I).busyPattern t0) :
    let k' := busyCount (pltrSchedule I).busyPattern t0
    ∃ b1 : ProcBounds I.horizon,
      b1.Tightens (pltrBounds I) ∧
      Schedule.BoundedInstanceFeasible I b1.lo b1.hi ∧
      (∀ s, b1.lo s ≤ b1.hi s ∧ b1.hi s ≤ I.numProcs) ∧
      (∀ s, k' - 1 ≤ b1.hi s) ∧
      (∀ s, t0 ≤ s → k' ≤ b1.hi s) ∧
      b1.lo t0 = 0 ∧ b1.hi t0 = k' ∧
      ¬ Schedule.BoundedInstanceFeasible I b1.lo (Function.update b1.hi t0 (k' - 1)) := by
  intro k'
  have htf := theorem_feasibility I hfeas
  have hk'_eq : (pltrBounds I).lo t0 = k' := (htf.2.2 t0).symm
  have hk'_le_m : k' ≤ I.numProcs := busyCount_le (pltrSchedule I).busyPattern t0
  -- Find the state right before iteration k' in pltrBoundsDown.
  have hdown : ∀ (r : ℕ) (b : ProcBounds I.horizon), r ≤ I.numProcs → PreProcInv I b r →
      k' ≤ r →
      (pltrBoundsDown I b r).lo t0 = k' →
      (∀ hpos : 0 < t0.val, (pltrBoundsDown I b r).lo ⟨t0.val - 1, by omega⟩ < k') →
      ∃ b1 : ProcBounds I.horizon,
        b1.Tightens (pltrBoundsDown I b r) ∧
        MidProcInv I b1 k' t0.val ∧
        b1.lo t0 = 0 ∧ b1.hi t0 = k' ∧
        ¬ Schedule.BoundedInstanceFeasible I b1.lo (Function.update b1.hi t0 (k' - 1)) := by
    intro r
    induction r with
    | zero => intro _ _ _ hle; omega
    | succ r ih =>
      intro b hrm hpre hk'_le hlo_eq hprev_lt
      simp only [pltrBoundsDown] at hlo_eq hprev_lt ⊢
      have hloop := pltrProcLoop_spec I (Nat.succ_pos r) 0 b (preProcInv_to_midProcInv hpre)
      set b_after := pltrProcLoop I (r + 1) b 0
      by_cases heq : k' = r + 1
      · have hrem_spec := pltrBoundsDown_spec I r (by omega) b_after hloop.2
        have hlo_after : b_after.lo t0 = r + 1 := by
          rcases hloop.2.split t0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h1le := (hrem_spec.1 t0).1
            have h2le := (hrem_spec.1 t0).2
            have hle_hi := hrem_spec.2.lo_le_hi t0
            omega
          · have h2le := (hrem_spec.1 t0).2
            have hle_hi := hrem_spec.2.lo_le_hi t0
            omega
        have hprev_after : ∀ hpos : 0 < t0.val, b_after.hi ⟨t0.val - 1, by omega⟩ = r := by
          intro hpos
          have hlt := hprev_lt hpos
          rcases hloop.2.split ⟨t0.val - 1, by omega⟩ with ⟨_, hgt⟩ | ⟨_, hhi⟩
          · have h1le := (hrem_spec.1 ⟨t0.val - 1, by omega⟩).1
            omega
          · exact hhi
        obtain ⟨b1, ht1, hmid1, hlo1, hhi1, hinfeas1⟩ :=
          pltrProcLoop_engagement_witness I (Nat.succ_pos r) 0 b (preProcInv_to_midProcInv hpre)
            t0 (Nat.zero_le _) hlo_after hprev_after
        exact ⟨b1, ht1.trans hrem_spec.1, heq ▸ hmid1, hlo1, heq ▸ hhi1, heq ▸ hinfeas1⟩
      · exact ih b_after (by omega) hloop.2 (by omega) hlo_eq hprev_lt
  have hprev_lo : ∀ hpos : 0 < t0.val, (pltrBounds I).lo ⟨t0.val - 1, by omega⟩ < k' := by
    intro hpos
    rw [← htf.2.2 ⟨t0.val - 1, by omega⟩]
    exact heng hpos
  obtain ⟨b1, htight, hmid, hlo0, hhi0, hinfeas⟩ :=
    hdown I.numProcs (ProcBounds.init I) le_rfl (preProcInv_init I hfeas) hk'_le_m hk'_eq hprev_lo
  refine ⟨b1, htight, hmid.feasible, fun s ↦ ⟨hmid.lo_le_hi s, hmid.hi_le_m s⟩, ?_, ?_, hlo0, hhi0,
    hinfeas⟩
  · intro s
    by_cases hlt : s.val < t0.val
    · rcases hmid.before_t s hlt with ⟨h1, h2⟩ | ⟨_, h2⟩ <;> omega
    · rcases hmid.from_t s (by omega) with ⟨h1, h2⟩ | ⟨_, h2⟩ <;> omega
  · intro s hs
    rcases hmid.from_t s hs with ⟨h1, h2⟩ | ⟨_, h2⟩ <;> omega

private theorem pltrProcLoop_keepBusy_stop_witness {J : Type*} (I : Instance J) {k : ℕ}
    (hk : 1 ≤ k) :
    ∀ (t : ℕ) (b : ProcBounds I.horizon), MidProcInv I b k t →
      ∀ t0 : Fin (I.horizon + 1), t ≤ t0.val →
        (pltrProcLoop I k b t).hi t0 = k - 1 →
        (∃ hpos : 0 < t0.val,
          k ≤ (pltrProcLoop I k b t).lo ⟨t0.val - 1, by omega⟩) →
        (t = t0.val →
          ¬ Schedule.BoundedInstanceFeasible I (Function.update b.lo t0 k) b.hi) →
        ∃ b2 : ProcBounds I.horizon,
          b2.Tightens (pltrProcLoop I k b t) ∧
          MidProcInv I b2 k t0.val ∧
          b2.lo t0 = 0 ∧ b2.hi t0 = k ∧
          ¬ Schedule.BoundedInstanceFeasible I (Function.update b2.lo t0 k) b2.hi := by
  intro t
  induction hrem : I.horizon + 1 - t using Nat.strongRecOn generalizing t with
  | ind rem ih =>
    intro b hinv t0 ht0_ge hhi_eq ⟨hpos, hprev_busy⟩ hstop_t
    by_cases heq_t : t = t0.val
    · have hrec_spec := pltrProcLoop_spec I hk t b hinv
      have hlo_hi : b.lo t0 = 0 ∧ b.hi t0 = k := by
        rcases hinv.from_t t0 (by omega) with ⟨h1, h2⟩ | hpair
        · have hle := (hrec_spec.1 t0).1
          have hlo_le := hrec_spec.2.lo_le_hi t0
          omega
        · exact hpair
      exact ⟨b, hrec_spec.1, heq_t ▸ hinv, hlo_hi.1, hlo_hi.2, hstop_t heq_t⟩
    · have ht_lt : t < t0.val := by omega
      rw [pltrProcLoop.eq_1] at hhi_eq hprev_busy ⊢
      have ht : t ≤ I.horizon := by omega
      rw [ite_eq_left ht] at hhi_eq hprev_busy ⊢
      have hstep := step_mid_inv I hk ht hinv
      set res1 := keepIdle I b k t
      have hres1_snd : res1.2 = keepIdleEnd I b k t := rfl
      by_cases ht1 : res1.2 ≤ I.horizon
      · rw [ite_eq_left ht1] at hhi_eq hprev_busy ⊢
        have hstep2 := hstep.2 ht1
        set res2 := keepBusy I res1.1 k res1.2
        have hres2_snd : res2.2 = keepBusyEnd I res1.1 k res1.2 := rfl
        have hprog : t < res2.2 := lt_of_le_of_lt hstep.1.1 hstep2.1
        rw [ite_eq_left hprog] at hhi_eq hprev_busy ⊢
        have hrec_spec := pltrProcLoop_spec I hk res2.2 res2.1 hstep2.2.2.2
        have htight1 : res1.1.Tightens (pltrProcLoop I k res2.1 res2.2) :=
          hstep2.2.2.1.trans hrec_spec.1
        by_cases hlt1 : t0.val ≤ res1.2
        · have hhi_prev : res1.1.hi ⟨t0.val - 1, by omega⟩ = k - 1 := by
            simp only [res1, keepIdle, ProcBounds.setIdle]
            split_ifs <;> omega
          have h2le := (htight1 ⟨t0.val - 1, by omega⟩).2
          have hlo_le := hrec_spec.2.lo_le_hi ⟨t0.val - 1, by omega⟩
          omega
        · by_cases hlt2 : t0.val < res2.2
          · have hlo2 : k ≤ res2.1.lo t0 := by
              simp only [res2, keepBusy, ProcBounds.setBusy]
              split_ifs
              · exact le_max_left _ _
              · omega
            have h1le := (hrec_spec.1 t0).1
            have hlo_le := hrec_spec.2.lo_le_hi t0
            omega
          · have hstop_res2 : res2.2 = t0.val →
                ¬ Schedule.BoundedInstanceFeasible I
                    (Function.update res2.1.lo t0 k) res2.1.hi := by
              intro hres2_eq
              have hk2 := keepBusyEnd_spec I (k := k) (t := res1.2) (by omega)
                hstep.1.2.2.2.feasible
              have hinfeas := hk2.2.2.2 (res2.2 + 1) (Nat.lt_succ_self res2.2) (by omega)
              have hupd_eq : Function.update res2.1.lo t0 k =
                  (res1.1.setBusy k res1.2 (res2.2 + 1)).lo := by
                ext s
                by_cases hst0 : s = t0
                · rw [hst0]
                  simp only [Function.update_self, ProcBounds.setBusy]
                  split_ifs
                  · rcases hstep.1.2.2.2.from_t t0 (by omega) with ⟨_, hgt⟩ | ⟨h0, _⟩
                    · have h1le := (htight1 t0).1
                      have hlo_le := hrec_spec.2.lo_le_hi t0
                      omega
                    · rw [h0, max_eq_left (Nat.zero_le k)]
                  · omega
                · simp only [Function.update_of_ne hst0, res2, keepBusy, ProcBounds.setBusy]
                  have hsne : s.val ≠ res2.2 := fun h ↦ hst0 (Fin.ext (by omega))
                  split_ifs <;> first | rfl | omega
              rw [hupd_eq]
              exact hinfeas
            exact ih (I.horizon + 1 - res2.2) (by omega) res2.2 rfl res2.1 hstep2.2.2.2
              t0 (by omega) hhi_eq ⟨hpos, hprev_busy⟩ hstop_res2
      · rw [ite_eq_right ht1] at hhi_eq hprev_busy ⊢
        have ht1_eq : res1.2 = I.horizon + 1 := by have := hstep.1.2.1; omega
        have hhi_prev : res1.1.hi ⟨t0.val - 1, by omega⟩ = k - 1 := by
          simp only [res1, keepIdle, ProcBounds.setIdle]
          split_ifs <;> omega
        have hlo_le := hstep.1.2.2.2.lo_le_hi ⟨t0.val - 1, by omega⟩
        omega

/-- **Processor-1 `keepBusy` stop witness** (`main.tex:662`): if slot `t0 > 0` is completely idle
in `pltrSchedule I` while `t0 - 1` is busy on processor `1`, then there exists a feasible
`ProcBounds` state `b2` looser than `pltrBounds I` with `∀ s ≥ t0, 1 ≤ b2.hi s`,
`∀ s ≥ t0, busyCount (pltrSchedule I).busyPattern s = 1 → b2.lo s = 0`, and bumping `b2.lo t0`
to `1` is infeasible. -/
theorem pltr_keepBusy_stop_bounds {J : Type*} [Fintype J] (I : Instance J)
    (hfeas : Schedule.InstanceFeasible I) {t0 : Fin (I.horizon + 1)}
    (hpos : 0 < t0.val)
    (hprev : 1 ≤ busyCount (pltrSchedule I).busyPattern ⟨t0.val - 1, by omega⟩)
    (hidle : busyCount (pltrSchedule I).busyPattern t0 = 0) :
    ∃ b2 : ProcBounds I.horizon,
      b2.Tightens (pltrBounds I) ∧
      Schedule.BoundedInstanceFeasible I b2.lo b2.hi ∧
      (∀ s, t0 ≤ s → 1 ≤ b2.hi s) ∧
      (∀ s, t0 ≤ s → busyCount (pltrSchedule I).busyPattern s = 1 → b2.lo s = 0) ∧
      ¬ Schedule.BoundedInstanceFeasible I (Function.update b2.lo t0 1) b2.hi := by
  have htf := theorem_feasibility I hfeas
  have hspec := pltrBounds_spec I hfeas
  -- Extract the state right before iteration k = 1 in pltrBoundsDown.
  have hbefore1 : ∀ (r : ℕ) (b : ProcBounds I.horizon), 1 ≤ r → r ≤ I.numProcs →
      PreProcInv I b r →
      ∃ b_pre1 : ProcBounds I.horizon,
        PreProcInv I b_pre1 1 ∧ pltrBoundsDown I b r = pltrProcLoop I 1 b_pre1 0 := by
    intro r
    induction r with
    | zero => intro _ h1; omega
    | succ r ih =>
      intro b _ hrm hpre
      cases r with
      | zero =>
        exact ⟨b, hpre, rfl⟩
      | succ r' =>
        simp only [pltrBoundsDown]
        have hloop := pltrProcLoop_spec I (by omega) 0 b (preProcInv_to_midProcInv hpre)
        exact ih (pltrProcLoop I (r' + 2) b 0) (by omega) (by omega) hloop.2
  obtain ⟨b_pre1, hpre1, hpltr_eq⟩ :=
    hbefore1 I.numProcs (ProcBounds.init I) I.numProcs_pos le_rfl (preProcInv_init I hfeas)
  have hhi0 : (pltrProcLoop I 1 b_pre1 0).hi t0 = 0 := by
    have h1 : (pltrBounds I).lo t0 = 0 := by rw [← htf.2.2 t0, hidle]
    have h2 : (pltrBounds I).hi t0 = 0 := by rw [← hspec.2.1 t0, h1]
    simpa only [pltrBounds, hpltr_eq] using h2
  have hprev1 : 1 ≤ (pltrProcLoop I 1 b_pre1 0).lo ⟨t0.val - 1, by omega⟩ := by
    have h1 : 1 ≤ (pltrBounds I).lo ⟨t0.val - 1, by omega⟩ := by
      rw [← htf.2.2 ⟨t0.val - 1, by omega⟩]
      exact hprev
    simpa only [pltrBounds, hpltr_eq] using h1
  obtain ⟨b2, htight2, hmid2, _, _, hinfeas2⟩ :=
    pltrProcLoop_keepBusy_stop_witness I le_rfl 0 b_pre1
      (preProcInv_to_midProcInv hpre1) t0 (Nat.zero_le _) hhi0 ⟨hpos, hprev1⟩
      (fun h ↦ absurd h (by omega))
  refine ⟨b2, ?_, hmid2.feasible, ?_, ?_, ?_⟩
  · simpa only [pltrBounds, hpltr_eq] using htight2
  · intro s hs
    rcases hmid2.from_t s hs with ⟨h1, h2⟩ | ⟨_, h2⟩ <;> omega
  · intro s hs hvol1
    rcases hmid2.from_t s hs with ⟨_, hgt⟩ | ⟨h0, _⟩
    · have hle : b2.lo s ≤ (pltrBounds I).lo s := by
        have := htight2 s
        simpa only [pltrBounds, hpltr_eq] using this.1
      have := htf.2.2 s
      omega
    · exact h0
  · exact hinfeas2

attribute [nolint defsWithUnderscore]
  ProcBounds.lo ProcBounds.hi ProcBounds.init ProcBounds.setIdle ProcBounds.setBusy
  ProcBounds.Tightens keepIdle keepBusy keepIdleEnd keepBusyEnd
  pltrBoundsDown pltrBounds pltrProcLoop pltrSchedule

end Papers.arxiv_2307_00949

end
