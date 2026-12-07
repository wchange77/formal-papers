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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2307_00949.CompressedFlow
public import Papers.arxiv_2307_00949.CriticalSets
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Running Time Analysis (`arXiv:2307.00949`, Section 6)

This file formalizes Section 6 and **Theorem `theorem:running_time`** (`main.tex:714–758`) of
Gunther Bidlingmaier, *Greedy Minimum-Energy Scheduling* (`arXiv:2307.00949`):

- **Plateaus and Busy-Interval Bound** (`IsPlateau`, `busyIntervals_card_le_jobs`,
  `main.tex:720–745`): constructs an injective Top-Left-to-Bottom-Right mapping `g` from all
  busy intervals across all processors of `S_pltr` into the job set `J`, proving that the total
  number of busy intervals is at most `n = |J|`.
- **Processor-Count Restriction and Subroutine Call Bound** (`ProcBounds.initRestricted`,
  `pltrTotalCalls`, `pltrBoundsDown_restricted_eq`, `pltrTotalCalls_le`, `main.tex:719–723`):
  restricting `PLTR` to `min m n` processors produces the identical schedule `pltrBounds I`
  using at most `3 * n` calls to `keepIdle` and `keepBusy`.
- **Compressed Flow Network Node Bound During `PLTR`** (`card_compressedVertex_query_le`,
  `main.tex:748–756`): every feasibility query issued by `keepIdle` or `keepBusy` has at most
  `2 * n + 2` bound-change points and hence at most `5 * n + 6` nodes (`O(n)`) in
  `compressedFlowNetwork`.
- **Binary Search for `keepIdle` / `keepBusy`** (`binSearchMax`, `binSearchQueries`,
  `binSearchMax_eq_keepIdleEnd`, `binSearchMax_eq_keepBusyEnd`, `main.tex:757`): each
  subroutine call terminates in at most `Nat.log 2 (d + 1) + 1` feasibility queries.
- **Theorem `theorem:running_time`** (`theorem_running_time`, `main.tex:715–758`): combines
  the `≤ 3 * n` subroutine calls, `≤ Nat.log 2 (d + 1) + 1` binary-search queries per call,
  and `≤ 5 * n + 6` compressed flow-network nodes per query into the `O(n f log d)` bound
  `3 * n * (Nat.log 2 (d + 1) + 1) * f`.

## Main definitions

- `IsPlateau`: plateau busy interval (`main.tex:729`).
- `ProcBounds.initRestricted`, `pltrProcLoopCalls`, `pltrBoundsDownCalls`, `pltrTotalCalls`:
  exact subroutine-call counter for processor-restricted `PLTR`.
- `binSearchMax`, `binSearchQueries`: midpoint binary search and query counter.

## Main results

- `busyIntervals_card_le_jobs`: total busy intervals across all processors of `S_pltr` is `≤ n`.
- `pltrTotalCalls_le`: total `keepIdle`/`keepBusy` calls of `PLTR` is `≤ 3 * n`.
- `theorem_running_time`: Theorem `theorem:running_time` (`main.tex:715–758`).

## References

* Gunther Bidlingmaier, *Greedy Minimum-Energy Scheduling*, `arXiv:2307.00949`.
-/

public section

namespace Papers.arxiv_2307_00949

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Plateaus and Busy-Interval Bound `≤ n` (`main.tex:720–745`) -/

/-- A busy interval `B'` on processor `l` is a *plateau on `l`* (`main.tex:729`) if every slot
of `B'` is idle on all processors strictly above `l`. -/
def IsPlateau {m d : ℕ} (b : Fin m → Fin (d + 1) → Bool) (l : Fin m) (B' : TimeInterval d) : Prop :=
  IsBusyInterval (b l) B' ∧ ∀ t ∈ B'.toFinset, ∀ p : Fin m, l < p → b p t = false

/-- Characterization of `IsPlateau`. -/
theorem isPlateau_iff {m d : ℕ} {b : Fin m → Fin (d + 1) → Bool} {l : Fin m}
    {B' : TimeInterval d} :
    IsPlateau b l B' ↔
      IsBusyInterval (b l) B' ∧ ∀ t ∈ B'.toFinset, ∀ p : Fin m, l < p → b p t = false := by
  exact Iff.rfl

/-- Under `HasStairProperty`, every slot of a plateau on `l` has `busyCount = l.val + 1`. -/
private theorem busyCount_eq_of_isPlateau {m d : ℕ} {b : Fin m → Fin (d + 1) → Bool}
    (hstair : HasStairProperty b) {l : Fin m} {B' : TimeInterval d}
    (hP : IsPlateau b l B') {t : Fin (d + 1)} (ht : t ∈ B'.toFinset) :
    busyCount b t = l.val + 1 := by
  have hge : l.val + 1 ≤ busyCount b t := (hstair.busy_iff_lt_busyCount l t).mp (hP.1.1 t ht)
  have hle : busyCount b t ≤ l.val + 1 := by
    by_contra hgt
    have hlt_m : l.val + 1 < m := lt_of_lt_of_le (by omega) (busyCount_le b t)
    let p : Fin m := ⟨l.val + 1, hlt_m⟩
    have htrue : b p t = true := (hstair.busy_iff_lt_busyCount p t).mpr (by dsimp [p]; omega)
    have hfalse := hP.2 t ht p (show l.val < l.val + 1 by omega)
    rw [hfalse] at htrue
    exact absurd htrue (by decide)
  omega

/-- Distinct plateaus (even across different processors) are pairwise disjoint (`main.tex:730`). -/
theorem plateau_disjoint {m d : ℕ} {b : Fin m → Fin (d + 1) → Bool}
    (hstair : HasStairProperty b) {l₁ l₂ : Fin m} {B₁ B₂ : TimeInterval d}
    (h₁ : IsPlateau b l₁ B₁) (h₂ : IsPlateau b l₂ B₂) (hne : (l₁, B₁) ≠ (l₂, B₂)) :
    Disjoint B₁.toFinset B₂.toFinset := by
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  have hc1 := busyCount_eq_of_isPlateau hstair h₁ ht₁
  have hc2 := busyCount_eq_of_isPlateau hstair h₂ ht₂
  have hl : l₁ = l₂ := Fin.ext (by omega)
  subst hl
  have hBne : B₁ ≠ B₂ := fun h ↦ hne (by rw [h])
  exact Finset.disjoint_left.mp (IsBusyInterval.disjoint_of_ne h₁.1 h₂.1 hBne) ht₁ ht₂

/-- Every busy interval `B` on processor `k` in a stair-property pattern contains a plateau on
some processor `l ≥ k`. -/
private theorem exists_plateau_subset {m d : ℕ} {b : Fin m → Fin (d + 1) → Bool}
    (hstair : HasStairProperty b) {k : Fin m} {B : TimeInterval d} (hB : IsBusyInterval (b k) B) :
    ∃ (l : Fin m) (B' : TimeInterval d), k ≤ l ∧ IsPlateau b l B' ∧ B'.toFinset ⊆ B.toFinset := by
  obtain ⟨t, htB, hmax⟩ := Finset.exists_max_image B.toFinset (busyCount b) B.toFinset_nonempty
  have hge : k.val + 1 ≤ busyCount b t := (hstair.busy_iff_lt_busyCount k t).mp (hB.1 t htB)
  have hlt_m : busyCount b t - 1 < m :=
    lt_of_lt_of_le (by omega) (busyCount_le b t)
  let l : Fin m := ⟨busyCount b t - 1, hlt_m⟩
  have hl_busy : b l t = true := (hstair.busy_iff_lt_busyCount l t).mpr (by dsimp [l]; omega)
  obtain ⟨B', ⟨hB', htB'⟩, _⟩ := existsUnique_isBusyInterval_of_busy hl_busy
  have hkl : k ≤ l := by change k.val ≤ busyCount b t - 1; omega
  have hB'_sub : B'.toFinset ⊆ B.toFinset := by
    have hk_on_B' : ∀ s ∈ B'.toFinset, b k s = true := fun s hs ↦
      hasStairProperty_iff.mp hstair s k l hkl (hB'.1 s hs)
    have hlo : B.lo ≤ B'.lo := by
      by_contra hlt
      have hlt' : B'.lo.val < B.lo.val := lt_of_not_ge hlt
      have hpos : 0 < B.lo.val := by omega
      have h1 : B.lo.val ≤ t.val := ((TimeInterval.mem_toFinset_iff B).mp htB).1
      have h2 : t.val ≤ B'.hi.val := ((TimeInterval.mem_toFinset_iff B').mp htB').2
      have hmem : (⟨B.lo.val - 1, by omega⟩ : Fin (d + 1)) ∈ B'.toFinset :=
        (TimeInterval.mem_toFinset_iff B').mpr
          ⟨by change B'.lo.val ≤ B.lo.val - 1; omega, by change B.lo.val - 1 ≤ B'.hi.val; omega⟩
      have htrue := hk_on_B' _ hmem
      have hfalse := hB.2.1 hpos
      rw [hfalse] at htrue; exact absurd htrue (by decide)
    have hhi : B'.hi ≤ B.hi := by
      by_contra hlt
      have hlt' : B.hi.val < B'.hi.val := lt_of_not_ge hlt
      have hlt_d : B.hi.val + 1 ≤ d := by have := B'.hi.isLt; omega
      have h1 : B'.lo.val ≤ t.val := ((TimeInterval.mem_toFinset_iff B').mp htB').1
      have h2 : t.val ≤ B.hi.val := ((TimeInterval.mem_toFinset_iff B).mp htB).2
      have hmem : (⟨B.hi.val + 1, by omega⟩ : Fin (d + 1)) ∈ B'.toFinset :=
        (TimeInterval.mem_toFinset_iff B').mpr
          ⟨by change B'.lo.val ≤ B.hi.val + 1; omega, by change B.hi.val + 1 ≤ B'.hi.val; omega⟩
      have htrue := hk_on_B' _ hmem
      have hfalse := hB.2.2 hlt_d
      rw [hfalse] at htrue; exact absurd htrue (by decide)
    intro s hs
    have hs' := (TimeInterval.mem_toFinset_iff B').mp hs
    exact (TimeInterval.mem_toFinset_iff B).mpr ⟨le_trans hlo hs'.1, le_trans hs'.2 hhi⟩
  refine ⟨l, B', hkl, ⟨hB', fun s hs p hlp ↦ ?_⟩, hB'_sub⟩
  have hle_max : busyCount b s ≤ busyCount b t := hmax s (hB'_sub hs)
  exact Bool.eq_false_iff.mpr fun htrue ↦ by
    have := (hstair.busy_iff_lt_busyCount p s).mp htrue
    have hlp' : l.val < p.val := hlp
    dsimp [l] at hlp'; omega

/-- For any busy interval `B` on `k` and its rightmost contained plateau `(l, B')`, at most
`l.val - k.val` busy intervals `(q, B'')` on processors `q > k` intersect `[B'.lo, B.hi]`
(`main.tex:731–733`). -/
private theorem card_busyIntervals_above_inter_le {m d : ℕ} {b : Fin m → Fin (d + 1) → Bool}
    (hstair : HasStairProperty b) {k l : Fin m} {B B' : TimeInterval d}
    (hB : IsBusyInterval (b k) B) (hP : IsPlateau b l B')
    (hB'_sub : B'.toFinset ⊆ B.toFinset)
    (hlast : ∀ (l' : Fin m) (B₀ : TimeInterval d), k ≤ l' → IsPlateau b l' B₀ →
      B₀.toFinset ⊆ B.toFinset → B₀.lo.val ≤ B'.lo.val) :
    let tail : TimeInterval d :=
      ⟨B'.lo, B.hi, ((TimeInterval.mem_toFinset_iff B).mp (hB'_sub B'.lo_mem_toFinset)).2⟩
    (Finset.univ.filter fun x : Fin m × TimeInterval d ↦
      k < x.1 ∧ IsBusyInterval (b x.1) x.2 ∧ (x.2.toFinset ∩ tail.toFinset).Nonempty).card ≤
      l.val - k.val := by
  classical
  intro tail
  let S := Finset.univ.filter fun x : Fin m × TimeInterval d ↦
    k < x.1 ∧ IsBusyInterval (b x.1) x.2 ∧ (x.2.toFinset ∩ tail.toFinset).Nonempty
  let target : Finset (Fin m) := Finset.univ.filter fun q : Fin m ↦ k < q ∧ q ≤ l
  have hcard_target : target.card = l.val - k.val := by
    have hbij : target.card = (Finset.Ioc k.val l.val).card := by
      refine Finset.card_bij (fun q _ ↦ q.val) (fun q hq ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun i hi ↦ ?_)
      · have hq' := (Finset.mem_filter.mp hq).2
        exact Finset.mem_Ioc.mpr ⟨hq'.1, hq'.2⟩
      · rw [Finset.mem_Ioc] at hi
        refine ⟨⟨i, by have := l.isLt; omega⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1, hi.2⟩
    rw [hbij, Nat.card_Ioc]
  rw [← hcard_target]
  -- Every `x = (q, B'') ∈ S` must contain `B'.lo` and have `q ≤ l`!
  have hprops : ∀ x ∈ S, x.1 ∈ target ∧ B'.lo ∈ x.2.toFinset := by
    intro ⟨q, B''⟩ hx
    have hx' := (Finset.mem_filter.mp hx).2
    have hkq : k < q := hx'.1
    have hB'' : IsBusyInterval (b q) B'' := hx'.2.1
    obtain ⟨s0, hs0⟩ := hx'.2.2
    have hs0_B'' := (Finset.mem_inter.mp hs0).1
    have hs0_tail := (TimeInterval.mem_toFinset_iff tail).mp (Finset.mem_inter.mp hs0).2
    -- First show `B'' ⊆ B` (since `q > k` and `B''` intersects `tail ⊆ B`).
    have hs0_B : s0 ∈ B.toFinset :=
      (TimeInterval.mem_toFinset_iff B).mpr
        ⟨le_trans ((TimeInterval.mem_toFinset_iff B).mp (hB'_sub B'.lo_mem_toFinset)).1 hs0_tail.1,
         hs0_tail.2⟩
    have hB''_sub_B : B''.toFinset ⊆ B.toFinset := by
      have hk_on : ∀ s ∈ B''.toFinset, b k s = true := fun s hs ↦
        hasStairProperty_iff.mp hstair s k q (le_of_lt hkq) (hB''.1 s hs)
      have hlo : B.lo ≤ B''.lo := by
        by_contra hlt
        have hlt' : B''.lo.val < B.lo.val := lt_of_not_ge hlt
        have hpos : 0 < B.lo.val := by omega
        have h1 : B.lo.val ≤ s0.val := ((TimeInterval.mem_toFinset_iff B).mp hs0_B).1
        have h2 : s0.val ≤ B''.hi.val := ((TimeInterval.mem_toFinset_iff B'').mp hs0_B'').2
        have hmem : (⟨B.lo.val - 1, by omega⟩ : Fin (d + 1)) ∈ B''.toFinset :=
          (TimeInterval.mem_toFinset_iff B'').mpr
            ⟨by change B''.lo.val ≤ B.lo.val - 1; omega,
             by change B.lo.val - 1 ≤ B''.hi.val; omega⟩
        have htrue := hk_on _ hmem
        have hfalse := hB.2.1 hpos
        rw [hfalse] at htrue; exact absurd htrue (by decide)
      have hhi : B''.hi ≤ B.hi := by
        by_contra hlt
        have hlt' : B.hi.val < B''.hi.val := lt_of_not_ge hlt
        have hlt_d : B.hi.val + 1 ≤ d := by have := B''.hi.isLt; omega
        have h1 : B''.lo.val ≤ s0.val := ((TimeInterval.mem_toFinset_iff B'').mp hs0_B'').1
        have h2 : s0.val ≤ B.hi.val := ((TimeInterval.mem_toFinset_iff B).mp hs0_B).2
        have hmem : (⟨B.hi.val + 1, by omega⟩ : Fin (d + 1)) ∈ B''.toFinset :=
          (TimeInterval.mem_toFinset_iff B'').mpr
            ⟨by change B''.lo.val ≤ B.hi.val + 1; omega,
             by change B.hi.val + 1 ≤ B''.hi.val; omega⟩
        have htrue := hk_on _ hmem
        have hfalse := hB.2.2 hlt_d
        rw [hfalse] at htrue; exact absurd htrue (by decide)
      intro s hs
      have hs' := (TimeInterval.mem_toFinset_iff B'').mp hs
      exact (TimeInterval.mem_toFinset_iff B).mpr ⟨le_trans hlo hs'.1, le_trans hs'.2 hhi⟩
    -- Second, `B''` cannot lie strictly to the right of `B'.lo` (otherwise a plateau inside `B''`
    -- has strictly larger `.lo` than `B'`, contradicting `hlast`!).
    have hBlo_le : B''.lo.val ≤ B'.lo.val := by
      obtain ⟨l₀, B₀, hql₀, hP₀, hB₀_sub⟩ := exists_plateau_subset hstair hB''
      have hle_last := hlast l₀ B₀ (le_of_lt (lt_of_lt_of_le hkq hql₀)) hP₀
        (hB₀_sub.trans hB''_sub_B)
      have hB''_le_B₀ : B''.lo.val ≤ B₀.lo.val :=
        ((TimeInterval.mem_toFinset_iff B'').mp (hB₀_sub B₀.lo_mem_toFinset)).1
      omega
    have hBhi_ge : B'.lo.val ≤ B''.hi.val :=
      le_trans hs0_tail.1 ((TimeInterval.mem_toFinset_iff B'').mp hs0_B'').2
    have hB'lo_mem : B'.lo ∈ B''.toFinset :=
      (TimeInterval.mem_toFinset_iff B'').mpr ⟨hBlo_le, hBhi_ge⟩
    have hql : q ≤ l := by
      by_contra hgt
      have hfalse := hP.2 B'.lo B'.lo_mem_toFinset q (lt_of_not_ge hgt)
      have htrue := hB''.1 B'.lo hB'lo_mem
      rw [hfalse] at htrue; exact absurd htrue (by decide)
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ q, hkq, hql⟩, hB'lo_mem⟩
  refine Finset.card_le_card_of_injOn Prod.fst (fun x hx ↦ (hprops x hx).1)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
  rcases x₁ with ⟨q₁, B₁⟩; rcases x₂ with ⟨q₂, B₂⟩
  dsimp only at heq
  subst heq
  congr 1
  have h1 := (Finset.mem_filter.mp hx₁).2.2.1
  have h2 := (Finset.mem_filter.mp hx₂).2.2.1
  have hm1 := (hprops (q₁, B₁) hx₁).2
  have hm2 := (hprops (q₁, B₂) hx₂).2
  by_contra hne
  exact Finset.disjoint_left.mp (IsBusyInterval.disjoint_of_ne h1 h2 hne) hm1 hm2

/-- Tight-set deadline lower bound (`main.tex:741–745`): given a busy interval `B` on `k` and a
plateau `B' ⊆ B` on `l ≥ k` in `S_pltr`, at least `(l.val - k.val) + 1` distinct jobs `j : J`
have deadline `I.deadline j ∈ [B'.lo, B.hi]`. -/
private theorem card_jobs_deadline_in_tail_ge {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) {k l : Fin I.numProcs} {B B' : TimeInterval I.horizon}
    (hB : IsBusyInterval ((pltrSchedule I).busyPattern k) B) (hkl : k ≤ l)
    (hP : IsPlateau (pltrSchedule I).busyPattern l B') (hB'_sub : B'.toFinset ⊆ B.toFinset) :
    l.val - k.val + 1 ≤
      (Finset.univ.filter fun j : J ↦ B'.lo.val ≤ I.deadline j ∧ I.deadline j ≤ B.hi.val).card := by
  classical
  have htf := theorem_feasibility I hfeas
  set S := pltrSchedule I
  let t : Fin (I.horizon + 1) := B'.lo
  have ht_eng : IsEngagement (S.busyPattern l) t := ⟨hP.1.1 t B'.lo_mem_toFinset, hP.1.2.1⟩
  obtain ⟨Q, hQ⟩ := lemma_critical I hfeas l t ht_eng
  have hQ' := isTightSet_iff.mp hQ
  have hvol_t : busyCount S.busyPattern t = l.val + 1 :=
    busyCount_eq_of_isPlateau htf.2.1 hP B'.lo_mem_toFinset
  let J' : Finset J := Finset.univ.filter fun j : J ↦ S.runsAt j t
  have hJ'_card : J'.card = l.val + 1 := by
    have hv := htf.1.vol_eq_sum_busyCount {t}
    rw [Finset.sum_singleton, Schedule.vol_eq_sum] at hv
    have hsum_eq : ∑ j : J, S.volJob j {t} = J'.card := by
      trans ∑ j : J, if S.runsAt j t then 1 else 0
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Schedule.volJob_eq_card]
        by_cases hj : S.runsAt j t
        · rw [ite_eq_left hj]
          have : ({t} : Finset _).filter (fun u ↦ S.runsAt j u) = {t} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hj⟩⟩
          rw [this, Finset.card_singleton]
        · rw [ite_eq_right hj]
          have : ({t} : Finset _).filter (fun u ↦ S.runsAt j u) = ∅ := by
            ext u; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
              iff_false, not_and]
            rintro rfl; exact hj
          rw [this, Finset.card_empty]
      · rw [Finset.card_filter]
    omega
  have hJ'_rel_dead : ∀ j ∈ J', B'.lo.val ≤ I.deadline j ∧ I.release j ≤ B'.lo.val := by
    intro j hj
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hj).2
    have hex := (Instance.mem_execInterval_iff I).mp (htf.1.in_exec p t j hp)
    exact ⟨hex.2, hex.1⟩
  let J_good := J'.filter fun j ↦ I.deadline j ≤ B.hi.val
  let J_over := J'.filter fun j ↦ B.hi.val < I.deadline j
  have hpart : J_good.card + J_over.card = J'.card := by
    have hdisj : Disjoint J_good J_over := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : J_good ∪ J_over = J' := by
      ext j
      simp only [Finset.mem_union, J_good, J_over, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h
        by_cases hd : I.deadline j ≤ B.hi.val
        · exact Or.inl ⟨h, hd⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hgood_sub : J_good ⊆
      Finset.univ.filter fun j : J ↦ B'.lo.val ≤ I.deadline j ∧ I.deadline j ≤ B.hi.val := by
    intro j hj
    have hm := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hJ'_rel_dead j hm.1).1, hm.2⟩
  -- Bound `J_over.card ≤ k.val`!
  have hover_le : J_over.card ≤ k.val := by
    by_cases hhi_eq : B.hi.val = I.horizon
    · have hemp : J_over = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have := (Finset.mem_filter.mp hj).2
        have := I.deadline_le_horizon j
        omega
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hlt_d : B.hi.val + 1 ≤ I.horizon := by have := B.hi.isLt; omega
      let sNext : Fin (I.horizon + 1) := ⟨B.hi.val + 1, by omega⟩
      have hsNext_vol : busyCount S.busyPattern sNext ≤ k.val := by
        by_contra hgt
        have htrue := (htf.2.1.busy_iff_lt_busyCount k sNext).mpr (by omega)
        have hfalse := hB.2.2 hlt_d
        rw [hfalse] at htrue; exact absurd htrue (by decide)
      have hsNext_notQ : sNext ∉ Q := by
        intro hmem
        have hle_s : t ≤ sNext := by
          have := ((TimeInterval.mem_toFinset_iff B).mp (hB'_sub B'.lo_mem_toFinset)).2
          change B'.lo.val ≤ B.hi.val + 1; omega
        have hge : l.val + 1 ≤ busyCount S.busyPattern sNext := hQ'.2.2.2 sNext hmem hle_s
        have hkl' : k.val ≤ l.val := hkl
        omega
      -- Every `j ∈ J_over` runs at `t ∈ Q` (`volJob j Q > 0`), and `sNext ∈ E_j \ Q`, so by
      -- tight forced volume `j` must run at `sNext`!
      have hover_runs : ∀ j ∈ J_over, S.runsAt j sNext := by
        intro j hj
        have hm := Finset.mem_filter.mp hj
        have hfv_j := (htf.1.fv_eq_vol_iff.mp hQ'.2.1) j
        have hvol_pos : 0 < S.volJob j Q := by
          rw [Schedule.volJob_eq_card]
          exact Finset.card_pos.mpr
            ⟨t, Finset.mem_filter.mpr ⟨hQ'.1, (Finset.mem_filter.mp hm.1).2⟩⟩
        rcases htf.1.fvJob_eq_volJob_iff.mp hfv_j with hz | hall
        · omega
        · refine hall sNext (Finset.mem_sdiff.mpr ⟨?_, hsNext_notQ⟩)
          rw [Instance.mem_execInterval_iff]
          have hrel := (hJ'_rel_dead j hm.1).2
          have := ((TimeInterval.mem_toFinset_iff B).mp (hB'_sub B'.lo_mem_toFinset)).2
          have := hm.2
          dsimp [sNext]; omega
      have hsub_sNext : J_over ⊆ Finset.univ.filter fun j : J ↦ S.runsAt j sNext :=
        fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hover_runs j hj⟩
      have hcard_sNext : (Finset.univ.filter fun j : J ↦ S.runsAt j sNext).card =
          busyCount S.busyPattern sNext := by
        have hv := htf.1.vol_eq_sum_busyCount {sNext}
        rw [Finset.sum_singleton, Schedule.vol_eq_sum] at hv
        rw [← hv]
        trans ∑ j : J, if S.runsAt j sNext then 1 else 0
        · rw [Finset.card_filter]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Schedule.volJob_eq_card]
          by_cases hj : S.runsAt j sNext
          · rw [ite_eq_left hj]
            have : ({sNext} : Finset _).filter (fun u ↦ S.runsAt j u) = {sNext} := by
              ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hj⟩⟩
            rw [this, Finset.card_singleton]
          · rw [ite_eq_right hj]
            have : ({sNext} : Finset _).filter (fun u ↦ S.runsAt j u) = ∅ := by
              ext u; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
                iff_false, not_and]
              rintro rfl; exact hj
            rw [this, Finset.card_empty]
      exact le_trans (Finset.card_le_card hsub_sNext) (by rw [hcard_sNext]; exact hsNext_vol)
  have hle_good := Finset.card_le_card hgood_sub
  omega

/-- **Busy-Interval Upper Bound (`main.tex:720–745`)**: the total number of busy intervals across
all processors of `S_pltr` is at most `n = Fintype.card J`. -/
theorem busyIntervals_card_le_jobs {J : Type*} [Fintype J] (I : Instance J)
    (hfeas : Schedule.InstanceFeasible I) :
    ∑ p : Fin I.numProcs, (busyIntervals ((pltrSchedule I).busyPattern p)).card ≤
      Fintype.card J := by
  classical
  have htf := theorem_feasibility I hfeas
  set S := pltrSchedule I
  let allB : Finset (Fin I.numProcs × TimeInterval I.horizon) :=
    Finset.univ.filter fun x ↦ IsBusyInterval (S.busyPattern x.1) x.2
  have hsum_eq : ∑ p : Fin I.numProcs, (busyIntervals (S.busyPattern p)).card = allB.card := by
    have hpart : allB = Finset.univ.biUnion fun p : Fin I.numProcs ↦
        (busyIntervals (S.busyPattern p)).map
          ⟨fun B ↦ (p, B), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨p, B⟩
      simp only [allB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, mem_busyIntervals_iff]
      exact ⟨fun h ↦ ⟨p, B, h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ by cases heq; exact h⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ ↦ (Finset.card_map _).symm
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_map] at hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := hx₁
      obtain ⟨_, _, hEq⟩ := hx₂
      exact hne (Prod.mk.inj hEq).1.symm
  rw [hsum_eq]
  -- Top-Left to Bottom-Right linear key: higher processors first, then earlier `.lo`.
  let tlbr (x : Fin I.numProcs × TimeInterval I.horizon) : ℕ :=
    (I.numProcs - 1 - x.1.val) * (I.horizon + 1) + x.2.lo.val
  have htlbr_inj : ∀ x ∈ allB, ∀ y ∈ allB, tlbr x = tlbr y → x = y := by
    intro ⟨p₁, B₁⟩ h₁ ⟨p₂, B₂⟩ h₂ heq
    dsimp only [tlbr] at heq
    have hp₁ := p₁.isLt; have hp₂ := p₂.isLt
    have hB₁ := B₁.lo.isLt; have hB₂ := B₂.lo.isLt
    have hp_eq : p₁ = p₂ := by
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (I.numProcs - 1 - p₂.val + 1) * (I.horizon + 1) ≤
            (I.numProcs - 1 - p₁.val) * (I.horizon + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
      · have : (I.numProcs - 1 - p₁.val + 1) * (I.horizon + 1) ≤
            (I.numProcs - 1 - p₂.val) * (I.horizon + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
    subst hp_eq
    congr 1
    have hlo_eq : B₁.lo = B₂.lo := Fin.ext (by omega)
    by_contra hBne
    exact Finset.disjoint_left.mp
      (IsBusyInterval.disjoint_of_ne (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 hBne)
      B₁.lo_mem_toFinset (hlo_eq ▸ B₂.lo_mem_toFinset)
  -- Handle the empty job set separately; otherwise construct injective `g` by induction.
  by_cases hJne : Nonempty J
  · have hind : ∀ (r : ℕ) (T : Finset (Fin I.numProcs × TimeInterval I.horizon)),
        T.card = r → T ⊆ allB →
        (∀ x ∈ T, ∀ y ∈ allB, tlbr y < tlbr x → y ∈ T) →
        ∃ g : Fin I.numProcs × TimeInterval I.horizon → J,
          Set.InjOn g T ∧ ∀ x ∈ T,
            x.2.lo.val ≤ I.deadline (g x) ∧ I.deadline (g x) ≤ x.2.hi.val := by
      intro r
      induction r with
      | zero =>
        intro T hcard _ _
        have hemp := Finset.card_eq_zero.mp hcard
        subst hemp
        exact ⟨fun _ ↦ Classical.choice hJne, by simp, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      | succ r ih =>
        intro T hcard hTsub hdown
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨xMax, hxMax_T, hxMax_max⟩ := Finset.exists_max_image T tlbr hTne
        let T' := T.erase xMax
        have hT'_card : T'.card = r := by
          have := Finset.card_erase_add_one hxMax_T
          dsimp only [T']; omega
        have hT'_sub : T' ⊆ allB := (Finset.erase_subset ..).trans hTsub
        have hT'_down : ∀ x ∈ T', ∀ y ∈ allB, tlbr y < tlbr x → y ∈ T' := by
          intro x hx y hy hlt
          have hx' := Finset.mem_erase.mp hx
          have hyT : y ∈ T := hdown x hx'.2 y hy hlt
          refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hyT⟩
          subst heq
          have := hxMax_max x hx'.2
          omega
        obtain ⟨g', hginj', hgdead'⟩ := ih T' hT'_card hT'_sub hT'_down
        rcases xMax with ⟨k, B⟩
        have hB : IsBusyInterval (S.busyPattern k) B := (Finset.mem_filter.mp (hTsub hxMax_T)).2
        -- Pick rightmost plateau `(l, B')` inside `B`.
        let plats := Finset.univ.filter fun x : Fin I.numProcs × TimeInterval I.horizon ↦
          k ≤ x.1 ∧ IsPlateau S.busyPattern x.1 x.2 ∧ x.2.toFinset ⊆ B.toFinset
        have hplats_ne : plats.Nonempty := by
          obtain ⟨l, B', hkl, hP, hsub⟩ := exists_plateau_subset htf.2.1 hB
          exact ⟨(l, B'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl, hP, hsub⟩⟩
        obtain ⟨⟨l, B'⟩, hpl_mem, hpl_max⟩ :=
          Finset.exists_max_image plats (fun x ↦ x.2.lo.val) hplats_ne
        have hpl := (Finset.mem_filter.mp hpl_mem).2
        have hlast : ∀ (l' : Fin I.numProcs) (B₀ : TimeInterval I.horizon),
            k ≤ l' → IsPlateau S.busyPattern l' B₀ → B₀.toFinset ⊆ B.toFinset →
            B₀.lo.val ≤ B'.lo.val := fun l' B₀ hkl' hP₀ hsub₀ ↦
          hpl_max (l', B₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl', hP₀, hsub₀⟩)
        -- Candidate jobs with `I.deadline j ∈ [B'.lo, B.hi]`.
        let candJobs : Finset J :=
          Finset.univ.filter fun j : J ↦ B'.lo.val ≤ I.deadline j ∧ I.deadline j ≤ B.hi.val
        have hcand_ge : l.val - k.val + 1 ≤ candJobs.card :=
          card_jobs_deadline_in_tail_ge hfeas hB hpl.1 hpl.2.1 hpl.2.2
        -- Count how many `y ∈ T'` have `g' y ∈ candJobs` — at most `l.val - k.val`!
        let used := T'.filter fun y ↦ g' y ∈ candJobs
        let tail : TimeInterval I.horizon :=
          ⟨B'.lo, B.hi, ((TimeInterval.mem_toFinset_iff B).mp (hpl.2.2 B'.lo_mem_toFinset)).2⟩
        have hused_sub : used ⊆ Finset.univ.filter
            fun y : Fin I.numProcs × TimeInterval I.horizon ↦
              k < y.1 ∧ IsBusyInterval (S.busyPattern y.1) y.2 ∧
                (y.2.toFinset ∩ tail.toFinset).Nonempty := by
          intro ⟨q, B''⟩ hy
          have hym := Finset.mem_filter.mp hy
          have hyT' := Finset.mem_erase.mp hym.1
          have hB'' : IsBusyInterval (S.busyPattern q) B'' :=
            (Finset.mem_filter.mp (hTsub hyT'.2)).2
          have hdead_y := hgdead' (q, B'') hym.1
          dsimp only at hdead_y
          have hdead_c := (Finset.mem_filter.mp hym.2).2
          have hlt_tlbr : tlbr (q, B'') < tlbr (k, B) := by
            have hle := hxMax_max (q, B'') hyT'.2
            refine lt_of_le_of_ne hle fun heq ↦
              hyT'.1 (htlbr_inj _ (hTsub hyT'.2) _ (hTsub hxMax_T) heq)
          have hkq : k < q := by
            by_contra hle
            have hqk : q ≤ k := le_of_not_gt hle
            rcases lt_or_eq_of_le hqk with hlt_qk | rfl
            · dsimp only [tlbr] at hlt_tlbr
              have hk_lt := k.isLt; have hq_lt := q.isLt
              have : (I.numProcs - 1 - k.val + 1) * (I.horizon + 1) ≤
                  (I.numProcs - 1 - q.val) * (I.horizon + 1) := Nat.mul_le_mul_right _ (by omega)
              have := B.lo.isLt; nlinarith
            · dsimp only [tlbr] at hlt_tlbr
              have hBlo_lt : B''.lo.val < B.lo.val := by omega
              have hBne : B'' ≠ B := fun h ↦ hyT'.1 (by rw [h])
              have hdisj := TimeInterval.disjoint_toFinset_iff.mp
                (IsBusyInterval.disjoint_of_ne hB'' hB hBne)
              have hhi_lt : B''.hi.val < B.lo.val := by
                rcases hdisj with h1 | h2
                · exact h1
                · have := B.lo_le_hi; have := B''.lo_le_hi; omega
              have hB'lo_ge : B.lo.val ≤ B'.lo.val :=
                ((TimeInterval.mem_toFinset_iff B).mp (hpl.2.2 B'.lo_mem_toFinset)).1
              omega
          have hdj_lt : I.deadline (g' (q, B'')) < I.horizon + 1 := by
            have := I.deadline_le_horizon (g' (q, B'')); omega
          let td : Fin (I.horizon + 1) := ⟨I.deadline (g' (q, B'')), hdj_lt⟩
          have hinter : (B''.toFinset ∩ tail.toFinset).Nonempty :=
            ⟨td, Finset.mem_inter.mpr ⟨(TimeInterval.mem_toFinset_iff B'').mpr hdead_y,
              (TimeInterval.mem_toFinset_iff tail).mpr hdead_c⟩⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkq, hB'', hinter⟩
        have hused_le : used.card ≤ l.val - k.val :=
          le_trans (Finset.card_le_card hused_sub)
            (card_busyIntervals_above_inter_le htf.2.1 hB hpl.2.1 hpl.2.2 hlast)
        have himg_le : (T'.image g' ∩ candJobs).card ≤ l.val - k.val := by
          have hsub_img : T'.image g' ∩ candJobs ⊆ used.image g' := by
            intro j hj
            have hm := Finset.mem_inter.mp hj
            obtain ⟨y, hyT', rfl⟩ := Finset.mem_image.mp hm.1
            exact Finset.mem_image_of_mem g' (Finset.mem_filter.mpr ⟨hyT', hm.2⟩)
          exact le_trans (Finset.card_le_card hsub_img) (le_trans Finset.card_image_le hused_le)
        have hdiff_ne : (candJobs \ T'.image g').Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : candJobs ⊆ T'.image g' := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have heq : T'.image g' ∩ candJobs = candJobs := Finset.inter_eq_right.mpr hsub
          rw [heq] at himg_le
          omega
        obtain ⟨jStar, hjStar⟩ := hdiff_ne
        have hjStar_cand := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hjStar).1).2
        have hjStar_not := (Finset.mem_sdiff.mp hjStar).2
        let g : Fin I.numProcs × TimeInterval I.horizon → J :=
          fun x ↦ if x = (k, B) then jStar else g' x
        refine ⟨g, ?_, ?_⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          by_cases h1 : x₁ = (k, B) <;> by_cases h2 : x₂ = (k, B)
          · rw [h1, h2]
          · simp only [g, ite_eq_left h1, ite_eq_right h2] at heq
            exact absurd (heq ▸ Finset.mem_image_of_mem g' (Finset.mem_erase.mpr ⟨h2, hx₂⟩))
              hjStar_not
          · simp only [g, ite_eq_right h1, ite_eq_left h2] at heq
            exact absurd (heq.symm ▸ Finset.mem_image_of_mem g' (Finset.mem_erase.mpr ⟨h1, hx₁⟩))
              hjStar_not
          · simp only [g, ite_eq_right h1, ite_eq_right h2] at heq
            exact hginj' (Finset.mem_erase.mpr ⟨h1, hx₁⟩) (Finset.mem_erase.mpr ⟨h2, hx₂⟩) heq
        · intro x hx
          by_cases h1 : x = (k, B)
          · subst h1
            simp only [g, ite_eq_left rfl]
            have hlo := ((TimeInterval.mem_toFinset_iff B).mp (hpl.2.2 B'.lo_mem_toFinset)).1
            exact ⟨le_trans hlo hjStar_cand.1, hjStar_cand.2⟩
          · simp only [g, ite_eq_right h1]
            exact hgdead' x (Finset.mem_erase.mpr ⟨h1, hx⟩)
    obtain ⟨g, hginj, _⟩ := hind allB.card allB rfl le_rfl (fun _ _ y hy _ ↦ hy)
    have hle := Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) hginj
    simpa [Finset.card_univ] using hle
  · -- If `J` is empty, `I.totalProcVol = 0`, so `S_pltr` has no busy slots and `allB = ∅`.
    have hemp_allB : allB = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ⟨p, B⟩ hmem
      have hB := (Finset.mem_filter.mp hmem).2
      have htrue := hB.1 B.lo B.lo_mem_toFinset
      rw [Schedule.busyPattern_eq_isSome] at htrue
      obtain ⟨j, _⟩ := Option.isSome_iff_exists.mp htrue
      exact hJne ⟨j⟩
    rw [hemp_allB, Finset.card_empty]
    exact Nat.zero_le _

/-! ### Processor-Count Restriction and `≤ 3 * n` Subroutine Calls (`main.tex:719–723`) -/

/-- Processor-restricted initial bounds `l_t = 0`, `m_t = min m n` (`main.tex:723`). -/
def ProcBounds.initRestricted {J : Type*} [Fintype J] (I : Instance J) : ProcBounds I.horizon where
  lo _ := 0
  hi _ := min I.numProcs (Fintype.card J)

/-- Exact count of `keepIdle` and `keepBusy` calls executed by `pltrProcLoop I k b t`. -/
noncomputable def pltrProcLoopCalls {J : Type*} (I : Instance J) (k : ℕ) :
    ProcBounds I.horizon → ℕ → ℕ :=
  fun b t ↦
    if t ≤ I.horizon then
      let res1 := keepIdle I b k t
      if res1.2 ≤ I.horizon then
        let res2 := keepBusy I res1.1 k res1.2
        if t < res2.2 then
          2 + pltrProcLoopCalls I k res2.1 res2.2
        else
          2
      else
        1
    else
      0
termination_by _ t => I.horizon + 1 - t
decreasing_by
  dsimp only [res1, res2] at *
  omega

/-- Total `keepIdle`/`keepBusy` calls over `k, k - 1, ..., 1`. -/
noncomputable def pltrBoundsDownCalls {J : Type*} (I : Instance J) :
    ProcBounds I.horizon → ℕ → ℕ
  | _, 0 => 0
  | b, k + 1 =>
    pltrProcLoopCalls I (k + 1) b 0 + pltrBoundsDownCalls I (pltrProcLoop I (k + 1) b 0) k

/-- Total `keepIdle`/`keepBusy` calls made by `PLTR` when restricted to `min m n` processors
(`main.tex:721–723`). -/
noncomputable def pltrTotalCalls {J : Type*} [Fintype J] (I : Instance J) : ℕ :=
  pltrBoundsDownCalls I (ProcBounds.initRestricted I) (min I.numProcs (Fintype.card J))

/-- In any feasible schedule, at most `Fintype.card J` processors are busy at any slot `t`. -/
private theorem busyCount_le_card_jobs {J : Type*} [Fintype J] {I : Instance J} {S : Schedule I}
    (hS : S.IsFeasible) (t : Fin (I.horizon + 1)) :
    busyCount S.busyPattern t ≤ Fintype.card J := by
  classical
  have hv := hS.vol_eq_sum_busyCount {t}
  rw [Finset.sum_singleton, Schedule.vol_eq_sum] at hv
  rw [← hv]
  calc ∑ j : J, S.volJob j {t}
      ≤ ∑ _j : J, 1 := Finset.sum_le_sum fun j _ ↦ by
        simpa using S.volJob_le_card j {t}
    _ = Fintype.card J := by simp

/-- Restricting `PLTR` to `min m n` processors produces the exact same final `pltrBounds I`
(`main.tex:723`). -/
theorem pltrBoundsDown_restricted_eq {J : Type*} [Fintype J] (I : Instance J)
    (hfeas : Schedule.InstanceFeasible I) :
    pltrBoundsDown I (ProcBounds.initRestricted I) (min I.numProcs (Fintype.card J)) =
      pltrBounds I := by
  rw [pltrBounds_eq]
  -- Prove by induction on `k` from `m` down to `min m n` that every `k > n` step simply lowers
  -- uniform `hi = k` to uniform `hi = k - 1`.
  have hstep_gt : ∀ (k : ℕ), Fintype.card J < k → k ≤ I.numProcs →
      let b : ProcBounds I.horizon := ⟨fun _ ↦ 0, fun _ ↦ k⟩
      pltrProcLoop I k b 0 = ⟨fun _ ↦ 0, fun _ ↦ k - 1⟩ := by
    intro k hkn hkm b
    have hfeas_b : Schedule.BoundedInstanceFeasible I b.lo b.hi := by
      obtain ⟨S, hS⟩ := (Schedule.instanceFeasible_iff I).mp hfeas
      exact (Schedule.boundedInstanceFeasible_iff ..).mpr
        ⟨S, hS, fun s ↦ ⟨Nat.zero_le _, by
          dsimp only [b]; exact le_trans (busyCount_le_card_jobs hS s) (by omega)⟩⟩
    have hfeas_all : Schedule.BoundedInstanceFeasible I
        (b.setIdle k 0 (I.horizon + 1)).lo (b.setIdle k 0 (I.horizon + 1)).hi := by
      obtain ⟨S, hS⟩ := (Schedule.instanceFeasible_iff I).mp hfeas
      refine (Schedule.boundedInstanceFeasible_iff ..).mpr ⟨S, hS, fun s ↦ ?_⟩
      rw [ProcBounds.setIdle_lo, ProcBounds.setIdle_hi, ite_eq_left ⟨Nat.zero_le _, s.isLt⟩]
      exact ⟨Nat.zero_le _, le_trans (busyCount_le_card_jobs hS s) (by omega)⟩
    have hspec := keepIdleEnd_spec I (b := b) (k := k) (t := 0) (Nat.zero_le _) hfeas_b
    have hend : keepIdleEnd I b k 0 = I.horizon + 1 := by
      by_contra hne
      exact hspec.2.2.2 (I.horizon + 1) (by omega) le_rfl hfeas_all
    rw [pltrProcLoop_unfold, ite_eq_left (Nat.zero_le _), keepIdle_eq]
    dsimp only
    rw [hend, ite_eq_right (by omega : ¬ I.horizon + 1 ≤ I.horizon)]
    ext s
    · rw [ProcBounds.setIdle_lo]
    · rw [ProcBounds.setIdle_hi, ite_eq_left ⟨Nat.zero_le _, s.isLt⟩]
  have hdown_gt : ∀ (r : ℕ), min I.numProcs (Fintype.card J) ≤ r → r ≤ I.numProcs →
      pltrBoundsDown I ⟨fun _ ↦ 0, fun _ ↦ r⟩ r =
        pltrBoundsDown I (ProcBounds.initRestricted I) (min I.numProcs (Fintype.card J)) := by
    intro r
    induction r with
    | zero =>
      intro hle _
      have h0 : min I.numProcs (Fintype.card J) = 0 := by omega
      rw [h0, pltrBoundsDown_zero, pltrBoundsDown_zero]
      ext s <;> simp [ProcBounds.initRestricted, h0]
    | succ r ih =>
      intro hle hrm
      by_cases heq : r + 1 = min I.numProcs (Fintype.card J)
      · rw [heq]; rfl
      · have hgt : Fintype.card J < r + 1 := by omega
        rw [pltrBoundsDown_succ, hstep_gt (r + 1) hgt hrm]
        simpa using ih (by omega) (by omega)
  have hinit_eq : ProcBounds.init I = ⟨fun _ ↦ 0, fun _ ↦ I.numProcs⟩ := by
    ext s
    · exact ProcBounds.init_lo I s
    · exact ProcBounds.init_hi I s
  rw [hinit_eq]
  exact (hdown_gt I.numProcs (min_le_left ..) le_rfl).symm

/-- Counting busy intervals with `t ≤ B.hi.val` (strictly decreasing across every `keepIdle` +
`keepBusy` iteration because `res1.2 ∈ B` gives `t ≤ B.hi.val` while infeasibility of extending
`keepBusy` to `res2.2 + 1` gives `B.hi.val < res2.2`). -/
private theorem pltrProcLoopCalls_le_hi {J : Type*} [Fintype J] (I : Instance J)
    (hfeas : Schedule.InstanceFeasible I) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs) :
    ∀ (t : ℕ) (b : ProcBounds I.horizon),
      MidProcInv I b k t →
      (pltrProcLoop I k b t).Tightens (pltrBounds I) →
      pltrProcLoopCalls I k b t ≤
        2 * ((busyIntervals ((pltrSchedule I).busyPattern ⟨k - 1, by omega⟩)).filter
          fun B ↦ t ≤ B.hi.val).card + 1 := by
  intro t
  induction hrem : I.horizon + 1 - t using Nat.strongRecOn generalizing t with
  | ind rem ih =>
    intro b hinv htight_final
    have htf := theorem_feasibility I hfeas
    set pk : Fin I.numProcs := ⟨k - 1, by omega⟩
    rw [pltrProcLoopCalls.eq_1]
    by_cases ht : t ≤ I.horizon
    · rw [ite_eq_left ht]
      have hstep := step_mid_inv I hk1 ht hinv
      set res1 := keepIdle I b k t
      have hres1_snd : res1.2 = keepIdleEnd I b k t := by simp [res1, keepIdle_eq]
      by_cases ht1 : res1.2 ≤ I.horizon
      · rw [ite_eq_left ht1]
        have hstep2 := hstep.2 ht1
        set res2 := keepBusy I res1.1 k res1.2
        have hres2_snd : res2.2 = keepBusyEnd I res1.1 k res1.2 := by simp [res2, keepBusy_eq]
        have hprog : t < res2.2 := lt_of_le_of_lt hstep.1.1 hstep2.1
        rw [ite_eq_left hprog]
        have hloop_eq : pltrProcLoop I k b t = pltrProcLoop I k res2.1 res2.2 := by
          rw [pltrProcLoop_unfold, ite_eq_left ht, ite_eq_left ht1, ite_eq_left hprog]
        have hrec := ih (I.horizon + 1 - res2.2) (by omega) res2.2 rfl res2.1 hstep2.2.2.2
          (hloop_eq ▸ htight_final)
        have hloop2_spec := pltrProcLoop_spec I hk1 res2.2 res2.1 hstep2.2.2.2
        have htight_res2 : res2.1.Tightens (pltrBounds I) :=
          hloop2_spec.1.trans (hloop_eq ▸ htight_final)
        let s1 : Fin (I.horizon + 1) := ⟨res1.2, by omega⟩
        have hs1_busy : (pltrSchedule I).busyPattern pk s1 = true := by
          have hlo_ge : k ≤ res2.1.lo s1 := by
            have hlo_sb : res2.1.lo s1 = max k (res1.1.lo s1) := by
              simp only [res2, keepBusy_eq, ProcBounds.setBusy_lo, s1]
              exact ite_eq_left ⟨le_rfl, hres2_snd ▸ hstep2.1⟩
            omega
          have hpltr_ge : k ≤ busyCount (pltrSchedule I).busyPattern s1 := by
            have := (htight_res2.bounds s1).1; have := htf.2.2 s1; omega
          exact (htf.2.1.busy_iff_lt_busyCount pk s1).mpr (by dsimp [pk]; omega)
        obtain ⟨B, ⟨hB, hs1_B⟩, _⟩ := existsUnique_isBusyInterval_of_busy hs1_busy
        have hBhi_ge : t ≤ B.hi.val := by
          have h1 : res1.2 ≤ B.hi.val := ((TimeInterval.mem_toFinset_iff B).mp hs1_B).2
          have h2 := hstep.1.1
          rw [hres1_snd] at h1; omega
        have hBhi_lt : B.hi.val < res2.2 := by
          by_cases hlt_d : res2.2 ≤ I.horizon
          · -- Show slot `s2 := res2.2` is idle on `pk` in `pltrSchedule I` (else `pltrSchedule I`
            -- witnesses feasibility of `res1.1.setBusy k res1.2 (res2.2 + 1)`!).
            let s2 : Fin (I.horizon + 1) := ⟨res2.2, by omega⟩
            have hs2_idle : (pltrSchedule I).busyPattern pk s2 = false := by
              by_contra hnt
              have htrue := Bool.eq_true_of_not_eq_false hnt
              have hk_le_vol := (htf.2.1.busy_iff_lt_busyCount pk s2).mp htrue
              have hk2 := keepBusyEnd_spec I (b := res1.1) (k := k) (t := res1.2)
                (by omega) hstep.1.2.2.2.feasible
              apply hk2.2.2.2 (res2.2 + 1) (by rw [hres2_snd]; exact Nat.lt_succ_self _) (by omega)
              refine (Schedule.boundedInstanceFeasible_iff ..).mpr
                ⟨pltrSchedule I, htf.1, fun s ↦ ?_⟩
              have hb2 := htight_res2.bounds s
              have hlo_eq := htf.2.2 s
              have hhi_eq := (pltrBounds_spec I hfeas).2.1 s
              rw [ProcBounds.setBusy_lo, ProcBounds.setBusy_hi]
              have hhi_r2 : res1.1.hi s = res2.1.hi s := by
                simp [res2, keepBusy_eq, ProcBounds.setBusy_hi]
              refine ⟨?_, by omega⟩
              split_ifs with hs
              · by_cases hlt2 : s.val < res2.2
                · have hlo_r2 : res2.1.lo s = max k (res1.1.lo s) := by
                    simp only [res2, keepBusy_eq, ProcBounds.setBusy_lo]
                    exact ite_eq_left ⟨hs.1, hres2_snd ▸ hlt2⟩
                  omega
                · have hseq : s = s2 := Fin.ext (by dsimp [s2]; omega)
                  rw [hseq]
                  have hb1 := (hstep2.2.2.1.bounds s2).1
                  have hlo2 := (htight_res2.bounds s2).1
                  have := htf.2.2 s2
                  dsimp [pk] at hk_le_vol
                  exact max_le (by omega) (by omega)
              · have hlo_r2 : res2.1.lo s = res1.1.lo s := by
                  simp only [res2, keepBusy_eq, ProcBounds.setBusy_lo]
                  exact ite_eq_right fun h ↦ hs ⟨h.1, by omega⟩
                omega
            by_contra hge
            have hmem : s2 ∈ B.toFinset :=
              (TimeInterval.mem_toFinset_iff B).mpr
                ⟨le_trans ((TimeInterval.mem_toFinset_iff B).mp hs1_B).1
                  (show s1.val ≤ s2.val by dsimp [s1, s2]; exact le_of_lt hstep2.1),
                 by change res2.2 ≤ B.hi.val; omega⟩
            have htrue := hB.1 s2 hmem
            rw [hs2_idle] at htrue; exact absurd htrue (by decide)
          · have := B.hi.isLt; omega
        have hssub :
            ((busyIntervals ((pltrSchedule I).busyPattern pk)).filter fun B' ↦ res2.2 ≤ B'.hi.val) ⊂
            ((busyIntervals ((pltrSchedule I).busyPattern pk)).filter fun B' ↦ t ≤ B'.hi.val) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun B' hB' ↦ ?_, fun heq ↦ ?_⟩
          · have hm := Finset.mem_filter.mp hB'
            exact Finset.mem_filter.mpr ⟨hm.1, le_trans (le_of_lt hprog) hm.2⟩
          · have hB_in : B ∈ (busyIntervals ((pltrSchedule I).busyPattern pk)).filter
                fun B' ↦ t ≤ B'.hi.val :=
              Finset.mem_filter.mpr ⟨mem_busyIntervals_iff.mpr hB, hBhi_ge⟩
            rw [← heq] at hB_in
            have := (Finset.mem_filter.mp hB_in).2
            omega
        have hlt_card := Finset.card_lt_card hssub
        omega
      · rw [ite_eq_right ht1]; omega
    · rw [ite_eq_right ht]; omega

/-- **Subroutine Call Bound (`main.tex:721–723`)**: `PLTR` restricted to `min m n` processors
makes at most `3 * n` calls to `keepIdle` and `keepBusy`. -/
theorem pltrTotalCalls_le {J : Type*} [Fintype J] (I : Instance J)
    (hfeas : Schedule.InstanceFeasible I) :
    pltrTotalCalls I ≤ 3 * Fintype.card J := by
  have hpre_rest :
      PreProcInv I (ProcBounds.initRestricted I) (min I.numProcs (Fintype.card J)) := by
    obtain ⟨S, hS⟩ := (Schedule.instanceFeasible_iff I).mp hfeas
    refine ⟨?_, fun _ ↦ Nat.zero_le _, fun _ ↦ min_le_left .., fun _ ↦ Or.inr ⟨rfl, rfl⟩⟩
    exact (Schedule.boundedInstanceFeasible_iff ..).mpr
      ⟨S, hS, fun s ↦ ⟨Nat.zero_le _, le_min (busyCount_le _ s) (busyCount_le_card_jobs hS s)⟩⟩
  have hdown_le : ∀ (r : ℕ) (hrm : r ≤ I.numProcs) (b : ProcBounds I.horizon),
      PreProcInv I b r →
      pltrBoundsDown I b r = pltrBounds I →
      pltrBoundsDownCalls I b r ≤
        ∑ p ∈ (Finset.univ : Finset (Fin I.numProcs)).filter (fun p ↦ p.val < r),
          (2 * (busyIntervals ((pltrSchedule I).busyPattern p)).card + 1) := by
    intro r
    induction r with
    | zero =>
      intro _ _ _ _
      simp [pltrBoundsDownCalls]
    | succ r ih =>
      intro hrm b hpre hfinal
      simp only [pltrBoundsDownCalls]
      have hloop_spec := pltrProcLoop_spec I (by omega : 1 ≤ r + 1) 0 b
        (preProcInv_to_midProcInv hpre)
      have hrem_spec := pltrBoundsDown_spec I r (by omega) (pltrProcLoop I (r + 1) b 0) hloop_spec.2
      rw [pltrBoundsDown_succ] at hfinal
      have hcalls_r := pltrProcLoopCalls_le_hi I hfeas (by omega : 1 ≤ r + 1) hrm 0 b
        (preProcInv_to_midProcInv hpre) (hfinal ▸ hrem_spec.1)
      have hfilt_all :
          ((busyIntervals ((pltrSchedule I).busyPattern ⟨r + 1 - 1, by omega⟩)).filter
            fun B ↦ 0 ≤ B.hi.val) =
            busyIntervals ((pltrSchedule I).busyPattern ⟨r, by omega⟩) := by
        ext B; simp
      rw [hfilt_all] at hcalls_r
      have hrec := ih (by omega) (pltrProcLoop I (r + 1) b 0) hloop_spec.2 hfinal
      let pr : Fin I.numProcs := ⟨r, by omega⟩
      have hpart : (Finset.univ.filter fun p : Fin I.numProcs ↦ p.val < r + 1) =
          insert pr (Finset.univ.filter fun p : Fin I.numProcs ↦ p.val < r) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, pr]
        omega
      have hnot : pr ∉ Finset.univ.filter fun p : Fin I.numProcs ↦ p.val < r := by
        simp [pr]
      rw [hpart, Finset.sum_insert hnot]
      change pltrProcLoopCalls I (r + 1) b 0 ≤
        2 * (busyIntervals ((pltrSchedule I).busyPattern pr)).card + 1 at hcalls_r
      omega
  have hbound := hdown_le (min I.numProcs (Fintype.card J)) (min_le_left ..)
    (ProcBounds.initRestricted I) hpre_rest (pltrBoundsDown_restricted_eq I hfeas)
  have hsum_split :
      ∑ p ∈ (Finset.univ : Finset (Fin I.numProcs)).filter
          (fun p ↦ p.val < min I.numProcs (Fintype.card J)),
        (2 * (busyIntervals ((pltrSchedule I).busyPattern p)).card + 1) ≤
      2 * (∑ p : Fin I.numProcs, (busyIntervals ((pltrSchedule I).busyPattern p)).card) +
        min I.numProcs (Fintype.card J) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
    have h1 : ∑ p ∈ (Finset.univ : Finset (Fin I.numProcs)).filter
          (fun p ↦ p.val < min I.numProcs (Fintype.card J)),
          (busyIntervals ((pltrSchedule I).busyPattern p)).card ≤
        ∑ p : Fin I.numProcs, (busyIntervals ((pltrSchedule I).busyPattern p)).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
    have h2 : ((Finset.univ : Finset (Fin I.numProcs)).filter
          fun p ↦ p.val < min I.numProcs (Fintype.card J)).card =
        min I.numProcs (Fintype.card J) := by
      have hle : min I.numProcs (Fintype.card J) ≤ I.numProcs := min_le_left ..
      have hbij : ((Finset.univ : Finset (Fin I.numProcs)).filter
            fun p ↦ p.val < min I.numProcs (Fintype.card J)).card =
          (Finset.range (min I.numProcs (Fintype.card J))).card := by
        refine Finset.card_bij (fun p _ ↦ p.val) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
          (fun i hi ↦ ?_)
        · exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        · rw [Finset.mem_range] at hi
          exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      rw [hbij, Finset.card_range]
    omega
  have hbusy_le := busyIntervals_card_le_jobs I hfeas
  have hmin_le : min I.numProcs (Fintype.card J) ≤ Fintype.card J := min_le_right ..
  unfold pltrTotalCalls
  omega

/-! ### `O(n)` Compressed Flow Network Size During Every `PLTR` Query (`main.tex:752–754`) -/

/-- Number of slots `s > 0` where `busyCount (pltrSchedule I).busyPattern` changes value is at
most `2 * n` (`main.tex:753–754`). -/
private theorem card_pltr_volChanges_le {J : Type*} [Fintype J] (I : Instance J)
    (hfeas : Schedule.InstanceFeasible I) :
    (Finset.univ.filter fun s : Fin (I.horizon + 1) ↦
      ∃ h : 0 < s.val,
        busyCount (pltrSchedule I).busyPattern s ≠
          busyCount (pltrSchedule I).busyPattern ⟨s.val - 1, by omega⟩).card ≤
      2 * Fintype.card J := by
  classical
  have htf := theorem_feasibility I hfeas
  set S := pltrSchedule I
  let up := Finset.univ.filter fun s : Fin (I.horizon + 1) ↦
    ∃ h : 0 < s.val, busyCount S.busyPattern ⟨s.val - 1, by omega⟩ < busyCount S.busyPattern s
  let down := Finset.univ.filter fun s : Fin (I.horizon + 1) ↦
    ∃ h : 0 < s.val, busyCount S.busyPattern s < busyCount S.busyPattern ⟨s.val - 1, by omega⟩
  have hsub : (Finset.univ.filter fun s : Fin (I.horizon + 1) ↦
      ∃ h : 0 < s.val,
        busyCount S.busyPattern s ≠ busyCount S.busyPattern ⟨s.val - 1, by omega⟩) ⊆
      up ∪ down := by
    intro s hs
    obtain ⟨hpos, hne⟩ := (Finset.mem_filter.mp hs).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hpos, hlt⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hpos, hgt⟩)
  let allB : Finset (Fin I.numProcs × TimeInterval I.horizon) :=
    Finset.univ.filter fun x ↦ IsBusyInterval (S.busyPattern x.1) x.2
  have hallB_le : allB.card ≤ Fintype.card J := by
    have hsum_eq : ∑ p : Fin I.numProcs, (busyIntervals (S.busyPattern p)).card = allB.card := by
      have hpart : allB = Finset.univ.biUnion fun p : Fin I.numProcs ↦
          (busyIntervals (S.busyPattern p)).map
            ⟨fun B ↦ (p, B), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        ext ⟨p, B⟩
        simp only [allB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map, mem_busyIntervals_iff]
        exact ⟨fun h ↦ ⟨p, B, h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ by cases heq; exact h⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun p _ ↦ (Finset.card_map _).symm
      · intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro x hx₁ hx₂
        simp only [Finset.mem_map] at hx₁ hx₂
        obtain ⟨_, _, rfl⟩ := hx₁; obtain ⟨_, _, hEq⟩ := hx₂
        exact hne (Prod.mk.inj hEq).1.symm
    rw [← hsum_eq]; exact busyIntervals_card_le_jobs I hfeas
  -- Inject `up` into `allB` via `B.lo = s`.
  have hup_ex : ∀ s ∈ up, ∃ x ∈ allB, x.2.lo = s := by
    intro s hs
    obtain ⟨hpos, hlt⟩ := (Finset.mem_filter.mp hs).2
    have hlt_m : busyCount S.busyPattern s - 1 < I.numProcs :=
      lt_of_lt_of_le (by omega) (busyCount_le S.busyPattern s)
    let p : Fin I.numProcs := ⟨busyCount S.busyPattern s - 1, hlt_m⟩
    have heng : IsEngagement (S.busyPattern p) s := by
      refine ⟨(htf.2.1.busy_iff_lt_busyCount p s).mpr (by dsimp [p]; omega), fun _ ↦ ?_⟩
      exact Bool.eq_false_iff.mpr fun h ↦ by
        have := (htf.2.1.busy_iff_lt_busyCount p ⟨s.val - 1, by omega⟩).mp h
        dsimp [p] at this; omega
    obtain ⟨B, hB, hBlo⟩ := (isEngagement_iff_exists_busyInterval).mp heng
    exact ⟨(p, B), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩, hBlo⟩
  have hup_le : up.card ≤ allB.card := by
    refine Finset.card_le_card_of_injOn
      (fun s ↦ if h : s ∈ up then Classical.choose (hup_ex s h)
        else (⟨0, I.numProcs_pos⟩, TimeInterval.full I.horizon))
      (fun s hs ↦ by
        have hs' : s ∈ up := hs
        dsimp only; rw [dite_eq_left hs']; exact (Classical.choose_spec (hup_ex s hs')).1)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have hs₁' : s₁ ∈ up := hs₁; have hs₂' : s₂ ∈ up := hs₂
        dsimp only at heq; rw [dite_eq_left hs₁', dite_eq_left hs₂'] at heq
        have h1 := (Classical.choose_spec (hup_ex s₁ hs₁')).2
        have h2 := (Classical.choose_spec (hup_ex s₂ hs₂')).2
        rw [heq] at h1; exact h1.symm.trans h2)
  -- Inject `down` into `allB` via `B.hi.val + 1 = s.val`.
  have hdown_ex : ∀ s ∈ down, ∃ x ∈ allB, x.2.hi.val + 1 = s.val := by
    intro s hs
    obtain ⟨hpos, hlt⟩ := (Finset.mem_filter.mp hs).2
    let sPrev : Fin (I.horizon + 1) := ⟨s.val - 1, by omega⟩
    have hlt' : busyCount S.busyPattern s < busyCount S.busyPattern sPrev := hlt
    have hsPrev_val : sPrev.val = s.val - 1 := rfl
    have hlt_m : busyCount S.busyPattern sPrev - 1 < I.numProcs :=
      lt_of_lt_of_le (by omega) (busyCount_le S.busyPattern sPrev)
    let p : Fin I.numProcs := ⟨busyCount S.busyPattern sPrev - 1, hlt_m⟩
    have hprev_busy : S.busyPattern p sPrev = true :=
      (htf.2.1.busy_iff_lt_busyCount p sPrev).mpr (by dsimp [p]; omega)
    have hs_idle : S.busyPattern p s = false := Bool.eq_false_iff.mpr fun h ↦ by
      have := (htf.2.1.busy_iff_lt_busyCount p s).mp h
      dsimp [p] at this; omega
    obtain ⟨B, ⟨hB, hmem⟩, _⟩ := existsUnique_isBusyInterval_of_busy hprev_busy
    have hhi_eq : B.hi.val = s.val - 1 := by
      have hge : s.val - 1 ≤ B.hi.val := hsPrev_val ▸ ((TimeInterval.mem_toFinset_iff B).mp hmem).2
      by_contra hne
      have hmem_s : s ∈ B.toFinset :=
        (TimeInterval.mem_toFinset_iff B).mpr
          ⟨le_trans ((TimeInterval.mem_toFinset_iff B).mp hmem).1 (by omega), by omega⟩
      have htrue := hB.1 s hmem_s
      rw [hs_idle] at htrue; exact absurd htrue (by decide)
    exact ⟨(p, B), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩, by dsimp only; omega⟩
  have hdown_le : down.card ≤ allB.card := by
    refine Finset.card_le_card_of_injOn
      (fun s ↦ if h : s ∈ down then Classical.choose (hdown_ex s h)
        else (⟨0, I.numProcs_pos⟩, TimeInterval.full I.horizon))
      (fun s hs ↦ by
        have hs' : s ∈ down := hs
        dsimp only; rw [dite_eq_left hs']; exact (Classical.choose_spec (hdown_ex s hs')).1)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have hs₁' : s₁ ∈ down := hs₁; have hs₂' : s₂ ∈ down := hs₂
        dsimp only at heq; rw [dite_eq_left hs₁', dite_eq_left hs₂'] at heq
        have h1 := (Classical.choose_spec (hdown_ex s₁ hs₁')).2
        have h2 := (Classical.choose_spec (hdown_ex s₂ hs₂')).2
        rw [heq] at h1; exact Fin.ext (by omega))
  have hle_u := le_trans (Finset.card_le_card hsub) (Finset.card_union_le up down)
  omega

/-- At any intermediate `MidProcInv` state `b` tightening to `pltrBounds I`, any `setIdle` or
`setBusy` candidate query has at most `2 * n + 2` bound-change points and hence at most
`5 * n + 6` vertices in `compressedFlowNetwork` (`main.tex:753–754`). -/
theorem card_compressedVertex_query_le {J : Type*} [Fintype J] (I : Instance J)
    (hfeas : Schedule.InstanceFeasible I) {b : ProcBounds I.horizon} {k t t' : ℕ}
    (hinv : MidProcInv I b k t) (htight : b.Tightens (pltrBounds I)) :
    Fintype.card (CompressedVertex J
      (intervalCount I (b.setIdle k t t').lo (b.setIdle k t t').hi)) ≤ 5 * Fintype.card J + 6 ∧
    Fintype.card (CompressedVertex J
      (intervalCount I (b.setBusy k t t').lo (b.setBusy k t t').hi)) ≤ 5 * Fintype.card J + 6 := by
  have htf := theorem_feasibility I hfeas
  have hspec := pltrBounds_spec I hfeas
  -- Characterize `(b.lo s, b.hi s)` purely from `s.val < t` and `busyCount S_pltr s`.
  have hb_det : ∀ s : Fin (I.horizon + 1),
      (b.lo s, b.hi s) =
        if s.val < t then
          if k ≤ busyCount (pltrSchedule I).busyPattern s then
            (busyCount (pltrSchedule I).busyPattern s, busyCount (pltrSchedule I).busyPattern s)
          else (0, k - 1)
        else
          if k < busyCount (pltrSchedule I).busyPattern s then
            (busyCount (pltrSchedule I).busyPattern s, busyCount (pltrSchedule I).busyPattern s)
          else (0, k) := by
    intro s
    have hbt := htight.bounds s
    have hvol := htf.2.2 s
    have hhi_eq := hspec.2.1 s
    by_cases hst : s.val < t
    · rw [ite_eq_left hst]
      rcases hinv.before_t s hst with ⟨heq, hge⟩ | ⟨h0, hk⟩
      · have hv : busyCount (pltrSchedule I).busyPattern s = b.lo s := by omega
        rw [ite_eq_left (by omega : k ≤ busyCount (pltrSchedule I).busyPattern s)]
        exact Prod.ext hv.symm (by omega)
      · by_cases hk0 : k = 0
        · rw [ite_eq_left (by omega : k ≤ busyCount (pltrSchedule I).busyPattern s)]
          exact Prod.ext (by omega) (by omega)
        · rw [ite_eq_right (by omega : ¬ k ≤ busyCount (pltrSchedule I).busyPattern s)]
          exact Prod.ext h0 hk
    · rw [ite_eq_right hst]
      rcases hinv.from_t s (by omega) with ⟨heq, hgt⟩ | ⟨h0, hk⟩
      · have hv : busyCount (pltrSchedule I).busyPattern s = b.lo s := by omega
        rw [ite_eq_left (by omega : k < busyCount (pltrSchedule I).busyPattern s)]
        exact Prod.ext hv.symm (by omega)
      · rw [ite_eq_right (by omega : ¬ k < busyCount (pltrSchedule I).busyPattern s)]
        exact Prod.ext h0 hk
  let volChg : Finset (Fin (I.horizon + 1)) :=
    Finset.univ.filter fun s ↦ ∃ h : 0 < s.val,
      busyCount (pltrSchedule I).busyPattern s ≠
        busyCount (pltrSchedule I).busyPattern ⟨s.val - 1, by omega⟩
  let extra : Finset (Fin (I.horizon + 1)) :=
    Finset.univ.filter fun s ↦ s.val = t ∨ s.val = t'
  have hextra_le : extra.card ≤ 2 := by
    have hsub : extra ⊆ (Finset.univ.filter fun s : Fin (I.horizon + 1) ↦ s.val = t) ∪
        (Finset.univ.filter fun s : Fin (I.horizon + 1) ↦ s.val = t') := by
      intro s hs
      rcases (Finset.mem_filter.mp hs).2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have hc1 : (Finset.univ.filter fun s : Fin (I.horizon + 1) ↦ s.val = t).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦
        Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hc2 : (Finset.univ.filter fun s : Fin (I.horizon + 1) ↦ s.val = t').card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦
        Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hu := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  have hchg_bound : ∀ bq : ProcBounds I.horizon,
      (∀ s : Fin (I.horizon + 1), (hpos : 0 < s.val) → s.val ≠ t → s.val ≠ t' →
        busyCount (pltrSchedule I).busyPattern s =
          busyCount (pltrSchedule I).busyPattern ⟨s.val - 1, by omega⟩ →
        bq.lo s = bq.lo ⟨s.val - 1, by omega⟩ ∧ bq.hi s = bq.hi ⟨s.val - 1, by omega⟩) →
      (boundChangePoints bq.lo bq.hi).card ≤ 2 * Fintype.card J + 2 := by
    intro bq hconst
    have hsub : boundChangePoints bq.lo bq.hi ⊆ volChg ∪ extra := by
      intro s hs
      obtain ⟨hpos, hne⟩ := mem_boundChangePoints_iff.mp hs
      by_cases hst : s.val = t ∨ s.val = t'
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩)
      · push Not at hst
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, ?_⟩)
        intro hveq
        have heq := hconst s hpos hst.1 hst.2 hveq
        rcases hne with h1 | h2
        · exact h1 heq.1
        · exact h2 heq.2
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le volChg extra)
    have hvc : volChg.card ≤ 2 * Fintype.card J := card_pltr_volChanges_le I hfeas
    omega
  have hsame_b : ∀ s : Fin (I.horizon + 1), (hpos : 0 < s.val) → s.val ≠ t →
      busyCount (pltrSchedule I).busyPattern s =
        busyCount (pltrSchedule I).busyPattern ⟨s.val - 1, by omega⟩ →
      b.lo s = b.lo ⟨s.val - 1, by omega⟩ ∧ b.hi s = b.hi ⟨s.val - 1, by omega⟩ := by
    intro s hpos hnet hveq
    have h1 := hb_det s
    have h2 := hb_det ⟨s.val - 1, by omega⟩
    have hiff : s.val < t ↔ (⟨s.val - 1, by omega⟩ : Fin (I.horizon + 1)).val < t := by
      dsimp; omega
    have hp : (b.lo s, b.hi s) = (b.lo ⟨s.val - 1, by omega⟩, b.hi ⟨s.val - 1, by omega⟩) := by
      rw [h1, h2, hveq]
      by_cases hlt : s.val < t
      · rw [ite_eq_left hlt, ite_eq_left (hiff.mp hlt)]
      · rw [ite_eq_right hlt, ite_eq_right (fun h ↦ hlt (hiff.mpr h))]
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  constructor
  · have h1 := card_compressedVertex_le I (b.setIdle k t t').lo (b.setIdle k t t').hi
    have h2 := hchg_bound (b.setIdle k t t') fun s hpos hnt hnt' hveq ↦ by
      have hsb := hsame_b s hpos hnt hveq
      rw [ProcBounds.setIdle_lo, ProcBounds.setIdle_lo, ProcBounds.setIdle_hi,
        ProcBounds.setIdle_hi]
      refine ⟨hsb.1, ?_⟩
      have hiff : (t ≤ s.val ∧ s.val < t') ↔
          (t ≤ (⟨s.val - 1, by omega⟩ : Fin (I.horizon + 1)).val ∧
            (⟨s.val - 1, by omega⟩ : Fin (I.horizon + 1)).val < t') := by
        dsimp; omega
      by_cases h : t ≤ s.val ∧ s.val < t'
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hiff.mpr h')), hsb.2]
    omega
  · have h1 := card_compressedVertex_le I (b.setBusy k t t').lo (b.setBusy k t t').hi
    have h2 := hchg_bound (b.setBusy k t t') fun s hpos hnt hnt' hveq ↦ by
      have hsb := hsame_b s hpos hnt hveq
      rw [ProcBounds.setBusy_lo, ProcBounds.setBusy_lo, ProcBounds.setBusy_hi,
        ProcBounds.setBusy_hi]
      refine ⟨?_, hsb.2⟩
      have hiff : (t ≤ s.val ∧ s.val < t') ↔
          (t ≤ (⟨s.val - 1, by omega⟩ : Fin (I.horizon + 1)).val ∧
            (⟨s.val - 1, by omega⟩ : Fin (I.horizon + 1)).val < t') := by
        dsimp; omega
      by_cases h : t ≤ s.val ∧ s.val < t'
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h), hsb.1]
      · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hiff.mpr h')), hsb.1]
    omega

/-! ### Binary Search for `keepIdle` / `keepBusy` (`main.tex:757`) -/

/-- Upper-midpoint binary search finding the maximum `x ∈ [lo, hi]` satisfying an antitone
predicate `P` (`main.tex:757`). -/
def binSearchMax (P : ℕ → Prop) [DecidablePred P] (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := (lo + hi + 1) / 2
    if P mid then binSearchMax P mid hi else binSearchMax P lo (mid - 1)
  else lo
termination_by hi - lo
decreasing_by
  all_goals omega

/-- Exact number of oracle queries to `P` made by `binSearchMax P lo hi`. -/
def binSearchQueries (P : ℕ → Prop) [DecidablePred P] (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := (lo + hi + 1) / 2
    1 + if P mid then binSearchQueries P mid hi else binSearchQueries P lo (mid - 1)
  else 0
termination_by hi - lo
decreasing_by
  all_goals omega

/-- Correctness of `binSearchMax`: for any antitone `P` on `[lo, hi]` with `P lo`,
`binSearchMax P lo hi` returns the exact maximum `x ∈ [lo, hi]` with `P x`. -/
theorem binSearchMax_spec (P : ℕ → Prop) [DecidablePred P] :
    ∀ (lo hi : ℕ), lo ≤ hi → P lo →
      (∀ a b, lo ≤ a → a ≤ b → b ≤ hi → P b → P a) →
      let x := binSearchMax P lo hi
      lo ≤ x ∧ x ≤ hi ∧ P x ∧ ∀ y, x < y → y ≤ hi → ¬ P y := by
  intro lo hi
  induction hw : hi - lo using Nat.strongRecOn generalizing lo hi with
  | ind w ih =>
    intro hle hPlo hanti
    rw [binSearchMax.eq_1]
    by_cases hlt : lo < hi
    · rw [dite_eq_left hlt]
      dsimp only
      set mid := (lo + hi + 1) / 2
      by_cases hPmid : P mid
      · rw [ite_eq_left hPmid]
        have hrec := ih (hi - mid) (by omega) mid hi rfl (by omega) hPmid
          (fun a b h1 h2 h3 ↦ hanti a b (by omega) h2 h3)
        exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩
      · rw [ite_eq_right hPmid]
        have hrec := ih (mid - 1 - lo) (by omega) lo (mid - 1) rfl (by omega) hPlo
          (fun a b h1 h2 h3 ↦ hanti a b h1 h2 (by omega))
        refine ⟨hrec.1, by omega, hrec.2.2.1, fun y hgt hyhi hPy ↦ ?_⟩
        by_cases hy : y ≤ mid - 1
        · exact hrec.2.2.2 y hgt hy hPy
        · exact hPmid (hanti mid y (by omega) (by omega) hyhi hPy)
    · rw [dite_eq_right hlt]
      exact ⟨le_rfl, hle, hPlo, fun y hgt hyhi _ ↦ by omega⟩

/-- Logarithmic query bound for `binSearchMax`: at most `Nat.log 2 (hi - lo) + 1` queries. -/
theorem binSearchQueries_le (P : ℕ → Prop) [DecidablePred P] (lo hi : ℕ) :
    binSearchQueries P lo hi ≤ Nat.log 2 (hi - lo) + 1 := by
  induction hw : hi - lo using Nat.strongRecOn generalizing lo hi with
  | ind w ih =>
    rw [binSearchQueries.eq_1]
    by_cases hlt : lo < hi
    · rw [dite_eq_left hlt]
      dsimp only
      set mid := (lo + hi + 1) / 2
      have hlog_step : ∀ w' : ℕ, w' ≤ w / 2 →
          1 + (if w' = 0 then 0 else Nat.log 2 w' + 1) ≤ Nat.log 2 w + 1 := by
        intro w' hw'
        split_ifs with h0
        · omega
        · have hw2 : 2 ≤ w := by omega
          have h1 : Nat.log 2 w' ≤ Nat.log 2 (w / 2) := Nat.log_mono_right hw'
          have h2 : Nat.log 2 w = Nat.log 2 (w / 2) + 1 :=
            Nat.log_of_one_lt_of_le (by omega) hw2
          omega
      by_cases hPmid : P mid
      · rw [ite_eq_left hPmid]
        by_cases heq : hi - mid = 0
        · rw [binSearchQueries.eq_1, dite_eq_right (by omega : ¬ mid < hi)]; omega
        · have hrec := ih (hi - mid) (by omega) mid hi rfl
          have := hlog_step (hi - mid) (by omega)
          rw [ite_eq_right heq] at this
          omega
      · rw [ite_eq_right hPmid]
        by_cases heq : mid - 1 - lo = 0
        · rw [binSearchQueries.eq_1, dite_eq_right (by omega : ¬ lo < mid - 1)]; omega
        · have hrec := ih (mid - 1 - lo) (by omega) lo (mid - 1) rfl
          have := hlog_step (mid - 1 - lo) (by omega)
          rw [ite_eq_right heq] at this
          omega
    · rw [dite_eq_right hlt]; exact Nat.zero_le _

/-- `binSearchMax` computes `keepIdleEnd I b k t` identically in `≤ Nat.log 2 (d + 1) + 1`
feasibility queries (`main.tex:757`). -/
theorem binSearchMax_eq_keepIdleEnd {J : Type*} (I : Instance J) {b : ProcBounds I.horizon}
    {k t : ℕ} (ht : t ≤ I.horizon + 1) (hinv : MidProcInv I b k t)
    [DecidablePred fun t' ↦
      Schedule.BoundedInstanceFeasible I (b.setIdle k t t').lo (b.setIdle k t t').hi] :
    let P := fun t' ↦
      Schedule.BoundedInstanceFeasible I (b.setIdle k t t').lo (b.setIdle k t t').hi
    binSearchMax P t (I.horizon + 1) = keepIdleEnd I b k t ∧
    binSearchQueries P t (I.horizon + 1) ≤ Nat.log 2 (I.horizon + 1) + 1 := by
  intro P
  have hPt : P t := by simpa [P, ProcBounds.setIdle_self] using hinv.feasible
  have hanti : ∀ a c, t ≤ a → a ≤ c → c ≤ I.horizon + 1 → P c → P a := by
    intro a c hta hac _ hPc
    obtain ⟨S, hS⟩ := (Schedule.boundedInstanceFeasible_iff ..).mp hPc
    refine (Schedule.boundedInstanceFeasible_iff ..).mpr ⟨S, hS.feasible, fun s ↦ ?_⟩
    have hb := hS.bounds s
    rw [ProcBounds.setIdle_lo, ProcBounds.setIdle_hi] at hb ⊢
    refine ⟨hb.1, ?_⟩
    by_cases hsa : t ≤ s.val ∧ s.val < a
    · rw [ite_eq_left hsa]
      rw [ite_eq_left ⟨hsa.1, lt_of_lt_of_le hsa.2 hac⟩] at hb
      exact hb.2
    · rw [ite_eq_right hsa]
      by_cases hsc : t ≤ s.val ∧ s.val < c
      · rw [ite_eq_left hsc] at hb
        rcases hinv.from_t s hsc.1 with ⟨_, hgt⟩ | ⟨_, hk⟩
        · omega
        · omega
      · rw [ite_eq_right hsc] at hb; exact hb.2
  have hbs := binSearchMax_spec P t (I.horizon + 1) ht hPt hanti
  have hki := keepIdleEnd_spec I (k := k) ht hinv.feasible
  have heq : binSearchMax P t (I.horizon + 1) = keepIdleEnd I b k t := by
    apply le_antisymm
    · by_contra hgt
      exact hki.2.2.2 _ (lt_of_not_ge hgt) hbs.2.1 hbs.2.2.1
    · by_contra hgt
      exact hbs.2.2.2 _ (lt_of_not_ge hgt) hki.2.1 hki.2.2.1
  exact ⟨heq, le_trans (binSearchQueries_le P t (I.horizon + 1))
    (Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le _ _)) 1)⟩

/-- `binSearchMax` computes `keepBusyEnd I b k t` identically in `≤ Nat.log 2 (d + 1) + 1`
feasibility queries (`main.tex:757`). -/
theorem binSearchMax_eq_keepBusyEnd {J : Type*} (I : Instance J) {b : ProcBounds I.horizon}
    {k t : ℕ} (ht : t ≤ I.horizon + 1) (hfeas : Schedule.BoundedInstanceFeasible I b.lo b.hi)
    [DecidablePred fun t' ↦
      Schedule.BoundedInstanceFeasible I (b.setBusy k t t').lo (b.setBusy k t t').hi] :
    let P := fun t' ↦
      Schedule.BoundedInstanceFeasible I (b.setBusy k t t').lo (b.setBusy k t t').hi
    binSearchMax P t (I.horizon + 1) = keepBusyEnd I b k t ∧
    binSearchQueries P t (I.horizon + 1) ≤ Nat.log 2 (I.horizon + 1) + 1 := by
  intro P
  have hPt : P t := by simpa [P, ProcBounds.setBusy_self] using hfeas
  have hanti : ∀ a c, t ≤ a → a ≤ c → c ≤ I.horizon + 1 → P c → P a := by
    intro a c hta hac _ hPc
    obtain ⟨S, hS⟩ := (Schedule.boundedInstanceFeasible_iff ..).mp hPc
    refine (Schedule.boundedInstanceFeasible_iff ..).mpr ⟨S, hS.feasible, fun s ↦ ?_⟩
    have hb := hS.bounds s
    rw [ProcBounds.setBusy_lo, ProcBounds.setBusy_hi] at hb ⊢
    refine ⟨?_, hb.2⟩
    by_cases hsa : t ≤ s.val ∧ s.val < a
    · rw [ite_eq_left hsa]
      rw [ite_eq_left ⟨hsa.1, lt_of_lt_of_le hsa.2 hac⟩] at hb
      exact hb.1
    · rw [ite_eq_right hsa]
      by_cases hsc : t ≤ s.val ∧ s.val < c
      · rw [ite_eq_left hsc] at hb
        exact le_trans (le_max_right k (b.lo s)) hb.1
      · rw [ite_eq_right hsc] at hb; exact hb.1
  have hbs := binSearchMax_spec P t (I.horizon + 1) ht hPt hanti
  have hkb := keepBusyEnd_spec I (k := k) ht hfeas
  have heq : binSearchMax P t (I.horizon + 1) = keepBusyEnd I b k t := by
    apply le_antisymm
    · by_contra hgt
      exact hkb.2.2.2 _ (lt_of_not_ge hgt) hbs.2.1 hbs.2.2.1
    · by_contra hgt
      exact hbs.2.2.2 _ (lt_of_not_ge hgt) hkb.2.1 hkb.2.2.1
  exact ⟨heq, le_trans (binSearchQueries_le P t (I.horizon + 1))
    (Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le _ _)) 1)⟩

/-! ### Theorem `theorem:running_time` (`main.tex:715–758`) -/

/-- **Theorem `theorem:running_time`** (`main.tex:715–758`): for every feasible instance `I`
with `n = Fintype.card J`, time horizon `d = I.horizon`, and maximum-flow oracle time `f`:
1. `S_pltr` has at most `n` busy intervals across all processors.
2. Restricting `PLTR` to `min m n` processors yields the exact same `pltrBounds I` while making
   `pltrTotalCalls I ≤ 3 * n` calls to `keepIdle`/`keepBusy`.
3. Every `keepIdleEnd` / `keepBusyEnd` query during `PLTR` is computed identically via binary
   search in at most `Nat.log 2 (d + 1) + 1` feasibility queries, and each queried `(l, u)` is
   equivalent to max-flow `= P` on `compressedFlowNetwork I l u` with at most `5 * n + 6` nodes
   (`O(n)` nodes).
4. Consequently, the total flow-oracle running time is bounded by
   `pltrTotalCalls I * (Nat.log 2 (d + 1) + 1) * f ≤ 3 * n * (Nat.log 2 (d + 1) + 1) * f`
   (`O(n f log d)`). -/
theorem theorem_running_time {J : Type*} [Fintype J] (I : Instance J)
    (hfeas : Schedule.InstanceFeasible I) (f : ℕ) :
    let n := Fintype.card J
    let d := I.horizon
    (∑ p : Fin I.numProcs, (busyIntervals ((pltrSchedule I).busyPattern p)).card ≤ n) ∧
    (pltrBoundsDown I (ProcBounds.initRestricted I) (min I.numProcs n) = pltrBounds I) ∧
    (pltrTotalCalls I ≤ 3 * n) ∧
    (∀ (b : ProcBounds d) (k t t' : ℕ), MidProcInv I b k t → b.Tightens (pltrBounds I) →
      Fintype.card (CompressedVertex J
        (intervalCount I (b.setIdle k t t').lo (b.setIdle k t t').hi)) ≤ 5 * n + 6 ∧
      Fintype.card (CompressedVertex J
        (intervalCount I (b.setBusy k t t').lo (b.setBusy k t t').hi)) ≤ 5 * n + 6) ∧
    (∀ (l u : Fin (d + 1) → ℕ), (∀ s, l s ≤ u s) → (∀ s, u s ≤ I.numProcs) →
      (Schedule.BoundedInstanceFeasible I l u ↔
        (∑ s : Fin (d + 1), l s ≤ I.totalProcVol) ∧
        ∃ fl : (compressedFlowNetwork I l u).Flow,
          fl.IsMaxFlow ∧ fl.value = (I.totalProcVol : ℤ))) ∧
    (pltrTotalCalls I * (Nat.log 2 (d + 1) + 1) * f ≤ 3 * n * (Nat.log 2 (d + 1) + 1) * f) := by
  have hcalls := pltrTotalCalls_le I hfeas
  refine ⟨busyIntervals_card_le_jobs I hfeas, pltrBoundsDown_restricted_eq I hfeas, hcalls,
    fun b k t t' hinv htight ↦ card_compressedVertex_query_le I hfeas hinv htight,
    fun l u hlu hum ↦ compressedFlowNetwork_feasible_iff I hlu hum, ?_⟩
  exact Nat.mul_le_mul_right f (Nat.mul_le_mul_right (Nat.log 2 (I.horizon + 1) + 1) hcalls)

attribute [nolint defsWithUnderscore]
  ProcBounds.initRestricted IsPlateau binSearchMax binSearchQueries
  pltrBoundsDownCalls pltrProcLoopCalls pltrTotalCalls

end Papers.arxiv_2307_00949

end
