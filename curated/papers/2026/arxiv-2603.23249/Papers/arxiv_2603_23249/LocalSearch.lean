module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.OCO

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Insertion Neighborhood, Order-Space Connectivity, and Local Search

Formalization of the task-insertion neighborhood $N(w) \subset \mathcal{B}_f$, connectivity of the
feasible schedule-order space $\mathcal{B}_f(\mathcal{P})$ under task insertions, one-step SGS
local search, and finite-step reachability of an optimal schedule (Appendix A.3, Theorem 2, and
Figure 8) from Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun,
and Zaiwen Wen, *A Learning Method with Gap-Aware Generation for Heterogeneous DAG Scheduling*,
`arXiv:2603.23249v2` (`https://arxiv.org/abs/2603.23249v2`):

- **Task insertion moves and neighborhood**: `insertTask`, `IsInsertMove`, `insertNeighborhood`,
  `isScheduleOrder_insertTask`, `poolOrderRel_insertTask_iff`, `insertTask_cancel`,
  `insertNeighborhood_symm`, `mem_insertNeighborhood_self`.
- **Sink relocation and vertex-deletion reduction**: `insertAtPoolEnd`,
  `isFeasibleOrder_insertAtPoolEnd_of_isSink`, `eraseTask`, `restrictOrder`,
  `isFeasibleOrder_restrictOrder`, `liftOrder`, `isFeasibleOrder_liftOrder`,
  `liftOrder_mem_insertNeighborhood`.
- **Connectivity and Theorem 2**: `feasibleOrders_reflTransGen_insert`,
  `feasibleOrders_connected_under_insert`, `exists_optimal_schedule_insert_path`,
  `exists_optimal_sgs_insert_path_of_strict`, `exists_localSearchStep_min`.

## Main declarations

- `Papers.arxiv_2603_23249.insertTask`, `Papers.arxiv_2603_23249.IsInsertMove`,
  `Papers.arxiv_2603_23249.insertNeighborhood`
- `Papers.arxiv_2603_23249.isScheduleOrder_insertTask`,
  `Papers.arxiv_2603_23249.insertNeighborhood_symm`
- `Papers.arxiv_2603_23249.insertAtPoolEnd`,
  `Papers.arxiv_2603_23249.isFeasibleOrder_insertAtPoolEnd_of_isSink`,
  `Papers.arxiv_2603_23249.eraseTask`, `Papers.arxiv_2603_23249.restrictOrder`,
  `Papers.arxiv_2603_23249.liftOrder`
- `Papers.arxiv_2603_23249.feasibleOrders_connected_under_insert`,
  `Papers.arxiv_2603_23249.exists_optimal_schedule_insert_path`,
  `Papers.arxiv_2603_23249.exists_optimal_sgs_insert_path_of_strict`,
  `Papers.arxiv_2603_23249.exists_localSearchStep_min`

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Appendix A.3 (lines 1254–1300), Theorem 2, and Figure 8:
    `insertTask`, `IsInsertMove`, `insertNeighborhood`, `feasibleOrders_connected_under_insert`,
    `exists_optimal_schedule_insert_path`, `exists_optimal_sgs_insert_path_of_strict`,
    `exists_localSearchStep_min`.

## Formalization notes

- **Cross-pool relocation of the sink task in Theorem 2 (`\label{thm3}`, Step 1)**: The proof in
  Appendix A.3 (line 1289) adds the sink $v_0$ back to the end of its pool in $\tilde{w}$ for all
  $\ell = 0, \dots, L$ and omits the final cross-pool insertion move relocating $v_0$ from the end
  of $w.\mathrm{pool}(v_0)$ to the end of $w'.\mathrm{pool}(v_0)$ when these pools differ. Under
  the paper's generalized insertion neighborhood ("inserting a task into another position in a
  pool"), this final move is a single insertion in $N(\cdot)$ preserving $\mathcal{B}_f$.
- **SGS lifting in Theorem 2 (`\label{thm3}`, Step 2)**: Setting
  $x^{(i)} := S_{\mathrm{SGS}}(w^{(i)})$ for $i = 0, \dots, m$ requires
  $S_{\mathrm{SGS}}(T(x)) = x$ and $T(S_{\mathrm{SGS}}(w^{(i)})) = w^{(i)}$, which can fail when
  $x$ has idle delays or when same-pool tasks in $S_{\mathrm{SGS}}(w^{(i)})$ start simultaneously.
  Theorem 2 itself holds unconditionally (`exists_optimal_schedule_insert_path`) via
  `isFeasibleOrder_iff_exists_schedule` with $x^{(0)} := x$ and $x^{(m)} := x^\star$, and the
  explicit $S_{\mathrm{SGS}}$ construction holds under distinct same-pool start times
  (`exists_optimal_sgs_insert_path_of_strict`).
-/

public section

namespace Papers.arxiv_2603_23249

open Finset Function Relation

section InsertionMoves

variable {V C : Type*} {r : ℕ}

/-- Schedule order obtained from `w` by moving task `v` to 1-indexed rank `k` in pool `c`,
shifting ranks of other tasks in the affected pools to maintain contiguous 1-indexed ranks. -/
@[expose] def insertTask [DecidableEq V] [DecidableEq C] (w : ScheduleOrder V C) (v : V) (c : C)
    (k : ℕ) : ScheduleOrder V C where
  pool u := if u = v then c else w.pool u
  rank u :=
    if u = v then k
    else if w.pool v = c then
      if w.pool u = c then
        if k ≤ w.rank v then
          if k ≤ w.rank u ∧ w.rank u < w.rank v then w.rank u + 1 else w.rank u
        else
          if w.rank v < w.rank u ∧ w.rank u ≤ k then w.rank u - 1 else w.rank u
      else w.rank u
    else if w.pool u = w.pool v then
      if w.rank v < w.rank u then w.rank u - 1 else w.rank u
    else if w.pool u = c then
      if k ≤ w.rank u then w.rank u + 1 else w.rank u
    else w.rank u

lemma insertTask_def [DecidableEq V] [DecidableEq C] (w : ScheduleOrder V C) (v : V) (c : C)
    (k : ℕ) :
    insertTask w v c k =
      { pool := fun u ↦ if u = v then c else w.pool u
        rank := fun u ↦
          if u = v then k
          else if w.pool v = c then
            if w.pool u = c then
              if k ≤ w.rank v then
                if k ≤ w.rank u ∧ w.rank u < w.rank v then w.rank u + 1 else w.rank u
              else
                if w.rank v < w.rank u ∧ w.rank u ≤ k then w.rank u - 1 else w.rank u
            else w.rank u
          else if w.pool u = w.pool v then
            if w.rank v < w.rank u then w.rank u - 1 else w.rank u
          else if w.pool u = c then
            if k ≤ w.rank u then w.rank u + 1 else w.rank u
          else w.rank u } := rfl

@[simp, grind =] theorem insertTask_pool [DecidableEq V] [DecidableEq C]
    (w : ScheduleOrder V C) (v : V) (c : C) (k : ℕ) (u : V) :
    (insertTask w v c k).pool u = if u = v then c else w.pool u := rfl

@[simp] theorem insertTask_rank_self [DecidableEq V] [DecidableEq C]
    (w : ScheduleOrder V C) (v : V) (c : C) (k : ℕ) :
    (insertTask w v c k).rank v = k := by
  simp [insertTask]

@[simp] theorem insertTask_self [DecidableEq V] [DecidableEq C]
    (w : ScheduleOrder V C) (v : V) :
    insertTask w v (w.pool v) (w.rank v) = w := by
  ext u
  · by_cases hu : u = v <;> simp [hu]
  · by_cases hu : u = v
    · simp [hu]
    · simp only [insertTask, hu, ↓reduceIte, le_refl]
      split_ifs <;> omega

private lemma poolCount_insertTask_same [Fintype V] [DecidableEq V] [DecidableEq C]
    (w : ScheduleOrder V C) (v : V) {c : C} (hpc : w.pool v = c) (k : ℕ) (c' : C) :
    poolCount (insertTask w v c k) c' = poolCount w c' := by
  rw [poolCount_def, poolCount_def]
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [insertTask_pool]
  rcases eq_or_ne u v with rfl | hu
  · simp [hpc]
  · simp [hu]

private lemma filter_pool_insertTask_ne [Fintype V] [DecidableEq V] [DecidableEq C]
    (w : ScheduleOrder V C) (v : V) {c : C} (hpc : w.pool v ≠ c) (k : ℕ) :
    (Finset.univ.filter fun u ↦ (insertTask w v c k).pool u = w.pool v) =
      (Finset.univ.filter fun u ↦ w.pool u = w.pool v).erase v ∧
    (Finset.univ.filter fun u ↦ (insertTask w v c k).pool u = c) =
      insert v (Finset.univ.filter fun u ↦ w.pool u = c) := by
  refine ⟨?_, ?_⟩
  · ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    rw [insertTask_pool]
    rcases eq_or_ne u v with rfl | hu
    · simp [Ne.symm hpc]
    · simp [hu]
  · ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [insertTask_pool]
    rcases eq_or_ne u v with rfl | hu
    · simp
    · simp [hu]

theorem poolCount_insertTask [Fintype V] [DecidableEq V] [DecidableEq C]
    (w : ScheduleOrder V C) (v : V) (c : C) (k : ℕ) (c' : C) :
    poolCount (insertTask w v c k) c' =
      if w.pool v = c then poolCount w c'
      else if c' = c then poolCount w c + 1
      else if c' = w.pool v then poolCount w (w.pool v) - 1
      else poolCount w c' := by
  by_cases hvc : w.pool v = c
  · simp [hvc, poolCount_insertTask_same w v hvc k c']
  · have hfilt := filter_pool_insertTask_ne w v hvc k
    simp only [hvc, ↓reduceIte]
    by_cases hc' : c' = c
    · subst hc'
      have hv_not : v ∉ Finset.univ.filter (fun u ↦ w.pool u = c') := by
        simp [hvc]
      rw [poolCount_def, poolCount_def, hfilt.2, Finset.card_insert_of_notMem hv_not]
      simp
    · simp only [hc', ↓reduceIte]
      by_cases hcv : c' = w.pool v
      · simp only [hcv, ↓reduceIte]
        have hv_mem : v ∈ Finset.univ.filter (fun u ↦ w.pool u = w.pool v) := by simp
        rw [poolCount_def, poolCount_def, hfilt.1, Finset.card_erase_of_mem hv_mem]
      · simp only [hcv, ↓reduceIte, poolCount_def]
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [insertTask_pool]
        rcases eq_or_ne u v with rfl | hu
        · simp [Ne.symm hc', Ne.symm hcv]
        · simp [hu]

/-- Validity predicate for inserting task `v` at rank `k` in pool `c` on schedule order `w`:
`(v, c)` is action-compatible with `P` and `k` lies in `{1, ..., poolCount w c + δ}`. -/
@[expose] def IsInsertMove [Fintype V] [DecidableEq C] (P : Problem V C r)
    (w : ScheduleOrder V C) (v : V) (c : C) (k : ℕ) : Prop :=
  IsActionCompatible P (v, c) ∧ 1 ≤ k ∧ k ≤ poolCount w c + (if w.pool v = c then 0 else 1)

lemma isInsertMove_def [Fintype V] [DecidableEq C] (P : Problem V C r)
    (w : ScheduleOrder V C) (v : V) (c : C) (k : ℕ) :
    IsInsertMove P w v c k =
      (IsActionCompatible P (v, c) ∧ 1 ≤ k ∧
        k ≤ poolCount w c + (if w.pool v = c then 0 else 1)) := rfl

@[simp, grind =] theorem isInsertMove_iff [Fintype V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} {v : V} {c : C} {k : ℕ} :
    IsInsertMove P w v c k ↔
      IsActionCompatible P (v, c) ∧ 1 ≤ k ∧
        k ≤ poolCount w c + (if w.pool v = c then 0 else 1) := .rfl

private lemma image_Icc_same_pool (N r₀ k : ℕ) (hr1 : 1 ≤ r₀) (hr2 : r₀ ≤ N)
    (hk1 : 1 ≤ k) (hk2 : k ≤ N) :
    let φ : ℕ → ℕ := fun x ↦
      if x = r₀ then k
      else if k ≤ r₀ then (if k ≤ x ∧ x < r₀ then x + 1 else x)
      else (if r₀ < x ∧ x ≤ k then x - 1 else x)
    Finset.image φ (Finset.Icc 1 N) = Finset.Icc 1 N := by
  intro φ
  have hsub : Finset.image φ (Finset.Icc 1 N) ⊆ Finset.Icc 1 N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_Icc] at hx ⊢
    dsimp only [φ]
    split_ifs <;> omega
  have hinj : Set.InjOn φ (Finset.Icc 1 N) := by
    intro x₁ hx₁ x₂ hx₂ h
    rw [Finset.mem_coe, Finset.mem_Icc] at hx₁ hx₂
    dsimp only [φ] at h
    split_ifs at h <;> omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injOn hinj]

private lemma image_erase_source_pool (N r₀ : ℕ) (hr1 : 1 ≤ r₀) (hr2 : r₀ ≤ N) :
    let ψ : ℕ → ℕ := fun x ↦ if r₀ < x then x - 1 else x
    Finset.image ψ ((Finset.Icc 1 N).erase r₀) = Finset.Icc 1 (N - 1) := by
  intro ψ
  have hsub : Finset.image ψ ((Finset.Icc 1 N).erase r₀) ⊆ Finset.Icc 1 (N - 1) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_erase, Finset.mem_Icc] at hx
    rw [Finset.mem_Icc]
    dsimp only [ψ]
    split_ifs <;> omega
  have hinj : Set.InjOn ψ ((Finset.Icc 1 N).erase r₀) := by
    intro x₁ hx₁ x₂ hx₂ h
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at hx₁ hx₂
    dsimp only [ψ] at h
    split_ifs at h <;> omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hr1, hr2⟩),
    Nat.card_Icc, Nat.card_Icc]
  omega

private lemma image_insert_target_pool (N k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ N + 1) :
    let χ : ℕ → ℕ := fun x ↦ if k ≤ x then x + 1 else x
    insert k (Finset.image χ (Finset.Icc 1 N)) = Finset.Icc 1 (N + 1) := by
  intro χ
  have hsub : Finset.image χ (Finset.Icc 1 N) ⊆ (Finset.Icc 1 (N + 1)).erase k := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_erase, Finset.mem_Icc]
    dsimp only [χ]
    split_ifs <;> omega
  have hinj : Set.InjOn χ (Finset.Icc 1 N) := by
    intro x₁ hx₁ x₂ hx₂ h
    rw [Finset.mem_coe, Finset.mem_Icc] at hx₁ hx₂
    dsimp only [χ] at h
    split_ifs at h <;> omega
  have heq : Finset.image χ (Finset.Icc 1 N) = (Finset.Icc 1 (N + 1)).erase k := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hinj,
      Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hk1, hk2⟩), Nat.card_Icc, Nat.card_Icc]
    omega
  rw [heq, Finset.insert_erase (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)]

/-- Performing a valid insertion move on a valid schedule order yields a valid schedule order. -/
theorem isScheduleOrder_insertTask [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) {v : V} {c : C}
    {k : ℕ} (hins : IsInsertMove P w v c k) :
    IsScheduleOrder P (insertTask w v c k) := by
  refine ⟨fun u ↦ ?_, fun c' ↦ ?_⟩
  · by_cases hu : u = v
    · subst hu; simpa using hins.1
    · simpa [hu] using hw.compatible u
  · rw [poolCount_insertTask]
    by_cases hvc : w.pool v = c
    · simp only [hvc, ↓reduceIte]
      by_cases hc' : c' = c
      · subst hc'
        have hfilt : (Finset.univ.filter fun u ↦ (insertTask w v c' k).pool u = c') =
            Finset.univ.filter fun u ↦ w.pool u = c' := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [insertTask_pool]
          rcases eq_or_ne u v with rfl | hu
          · simp [hvc]
          · simp [hu]
        rw [hfilt]
        let φ : ℕ → ℕ := fun x ↦
          if x = w.rank v then k
          else if k ≤ w.rank v then (if k ≤ x ∧ x < w.rank v then x + 1 else x)
          else (if w.rank v < x ∧ x ≤ k then x - 1 else x)
        have hcomp : Finset.image (insertTask w v c' k).rank
              (Finset.univ.filter fun u ↦ w.pool u = c') =
            Finset.image φ (Finset.image w.rank (Finset.univ.filter fun u ↦ w.pool u = c')) := by
          rw [Finset.image_image]
          refine Finset.image_congr fun u hu ↦ ?_
          have hpu : w.pool u = c' := (Finset.mem_filter.mp hu).2
          by_cases huv : u = v
          · subst huv; simp [φ]
          · have hrne : w.rank u ≠ w.rank v := fun hr ↦
              huv (hw.eq_of_pool_eq_of_rank_eq (hpu.trans hvc.symm) hr)
            simp [φ, insertTask, huv, hpu, hvc, hrne]
        rw [hcomp, hw.image_rank_eq c']
        have hle : k ≤ poolCount w c' := by simpa [hvc] using hins.2.2
        exact image_Icc_same_pool (poolCount w c') (w.rank v) k (hw.one_le_rank v)
          (hvc ▸ hw.rank_le_poolCount v) hins.2.1 hle
      · have hfilt : (Finset.univ.filter fun u ↦ (insertTask w v c k).pool u = c') =
            Finset.univ.filter fun u ↦ w.pool u = c' := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [insertTask_pool]
          rcases eq_or_ne u v with rfl | hu
          · simp [hvc, Ne.symm hc']
          · simp [hu]
        rw [hfilt]
        have hrank : Finset.image (insertTask w v c k).rank
              (Finset.univ.filter fun u ↦ w.pool u = c') =
            Finset.image w.rank (Finset.univ.filter fun u ↦ w.pool u = c') := by
          refine Finset.image_congr fun u hu ↦ ?_
          have hpu : w.pool u = c' := (Finset.mem_filter.mp hu).2
          have huv : u ≠ v := fun h ↦ hc' (hpu.symm.trans (h ▸ hvc))
          simp [insertTask, huv, hpu, hvc, hc']
        rw [hrank, hw.image_rank_eq c']
    · simp only [hvc, ↓reduceIte]
      have hfilts := filter_pool_insertTask_ne w v hvc k
      by_cases hc' : c' = c
      · subst hc'
        simp only [↓reduceIte]
        let χ : ℕ → ℕ := fun x ↦ if k ≤ x then x + 1 else x
        have hcomp : Finset.image (insertTask w v c' k).rank
              (Finset.univ.filter fun u ↦ (insertTask w v c' k).pool u = c') =
            insert k (Finset.image χ
              (Finset.image w.rank (Finset.univ.filter fun u ↦ w.pool u = c'))) := by
          rw [hfilts.2, Finset.image_insert, insertTask_rank_self, Finset.image_image]
          congr 1
          refine Finset.image_congr fun u hu ↦ ?_
          have hpu : w.pool u = c' := (Finset.mem_filter.mp hu).2
          have huv : u ≠ v := fun h ↦ hvc (by simpa [h] using hpu)
          simp [χ, insertTask, huv, hvc, hpu, Ne.symm hvc]
        rw [hcomp, hw.image_rank_eq c']
        have hle : k ≤ poolCount w c' + 1 := by simpa [hvc] using hins.2.2
        exact image_insert_target_pool (poolCount w c') k hins.2.1 hle
      · simp only [hc', ↓reduceIte]
        by_cases hcv : c' = w.pool v
        · simp only [hcv, ↓reduceIte]
          let ψ : ℕ → ℕ := fun x ↦ if w.rank v < x then x - 1 else x
          have her : Finset.image w.rank
                ((Finset.univ.filter fun u ↦ w.pool u = w.pool v).erase v) =
              (Finset.image w.rank (Finset.univ.filter fun u ↦ w.pool u = w.pool v)).erase
                (w.rank v) := by
            ext m
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
              true_and]
            refine ⟨?_, ?_⟩
            · rintro ⟨u, ⟨huv, hpu⟩, rfl⟩
              exact ⟨fun hr ↦ huv (hw.eq_of_pool_eq_of_rank_eq hpu hr), ⟨u, hpu, rfl⟩⟩
            · rintro ⟨hmne, u, hpu, rfl⟩
              exact ⟨u, ⟨fun h ↦ hmne (congrArg w.rank h), hpu⟩, rfl⟩
          have hcomp : Finset.image (insertTask w v c k).rank
                (Finset.univ.filter fun u ↦ (insertTask w v c k).pool u = w.pool v) =
              Finset.image ψ
                (Finset.image w.rank
                  ((Finset.univ.filter fun u ↦ w.pool u = w.pool v).erase v)) := by
            rw [hfilts.1, Finset.image_image]
            refine Finset.image_congr fun u hu ↦ ?_
            have huv : u ≠ v := (Finset.mem_erase.mp hu).1
            have hpu : w.pool u = w.pool v :=
              (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
            simp [ψ, insertTask, huv, hvc, hpu]
          rw [hcomp, her, hw.image_rank_eq (w.pool v)]
          exact image_erase_source_pool (poolCount w (w.pool v)) (w.rank v) (hw.one_le_rank v)
            (hw.rank_le_poolCount v)
        · simp only [hcv, ↓reduceIte]
          have hfilt : (Finset.univ.filter fun u ↦ (insertTask w v c k).pool u = c') =
              Finset.univ.filter fun u ↦ w.pool u = c' := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [insertTask_pool]
            rcases eq_or_ne u v with rfl | hu
            · simp [Ne.symm hc', Ne.symm hcv]
            · simp [hu]
          rw [hfilt]
          have hrank : Finset.image (insertTask w v c k).rank
                (Finset.univ.filter fun u ↦ w.pool u = c') =
              Finset.image w.rank (Finset.univ.filter fun u ↦ w.pool u = c') := by
            refine Finset.image_congr fun u hu ↦ ?_
            have hpu : w.pool u = c' := (Finset.mem_filter.mp hu).2
            have huv : u ≠ v := fun h ↦ hcv (hpu.symm.trans (congrArg w.pool h))
            simp [insertTask, huv, hpu, hvc, hc', hcv]
          rw [hrank, hw.image_rank_eq c']

/-- Insertion preserves within-pool relative rank order among all tasks other than `v`. -/
theorem poolOrderRel_insertTask_iff [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) (v : V) (c : C)
    (k : ℕ) {u₁ u₂ : V} (hu₁ : u₁ ≠ v) (hu₂ : u₂ ≠ v) :
    poolOrderRel (insertTask w v c k) u₁ u₂ ↔ poolOrderRel w u₁ u₂ := by
  simp only [poolOrderRel_iff, insertTask_pool, hu₁, hu₂, ↓reduceIte]
  refine and_congr_right fun hp ↦ ?_
  have hr₁ : w.pool u₁ = w.pool v → w.rank u₁ ≠ w.rank v :=
    fun h hreq ↦ hu₁ (hw.eq_of_pool_eq_of_rank_eq h hreq)
  have hr₂ : w.pool u₂ = w.pool v → w.rank u₂ ≠ w.rank v :=
    fun h hreq ↦ hu₂ (hw.eq_of_pool_eq_of_rank_eq h hreq)
  by_cases hvc : w.pool v = c
  · by_cases hpc : w.pool u₁ = c
    · have hpu₂ : w.pool u₂ = c := hp.symm.trans hpc
      have h1 := hr₁ (hpc.trans hvc.symm)
      have h2 := hr₂ (hpu₂.trans hvc.symm)
      simp only [insertTask, hu₁, hu₂, ↓reduceIte, hvc, hpc, hpu₂]
      split_ifs <;> omega
    · have hpu₂ : w.pool u₂ ≠ c := fun h ↦ hpc (hp.trans h)
      simp [insertTask, hu₁, hu₂, hvc, hpc, hpu₂]
  · by_cases hpv : w.pool u₁ = w.pool v
    · have hpu₂ : w.pool u₂ = w.pool v := hp.symm.trans hpv
      have h1 := hr₁ hpv
      have h2 := hr₂ hpu₂
      simp only [insertTask, hu₁, hu₂, ↓reduceIte, hvc, hpv, hpu₂]
      split_ifs <;> omega
    · have hpu₂ : w.pool u₂ ≠ w.pool v := fun h ↦ hpv (hp.trans h)
      by_cases hpc : w.pool u₁ = c
      · have hpc₂ : w.pool u₂ = c := hp.symm.trans hpc
        simp only [insertTask, hu₁, hu₂, ↓reduceIte, hvc, Ne.symm hvc, hpc, hpc₂]
        split_ifs <;> omega
      · have hpc₂ : w.pool u₂ ≠ c := fun h ↦ hpc (hp.trans h)
        simp [insertTask, hu₁, hu₂, hvc, hpv, hpu₂, hpc, hpc₂]

/-- Reinserting `v` back at its original pool and rank cancels `insertTask`. -/
theorem insertTask_cancel [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) (v : V) (c : C)
    (k : ℕ) :
    insertTask (insertTask w v c k) v (w.pool v) (w.rank v) = w := by
  ext u
  · by_cases hu : u = v <;> simp [hu]
  · by_cases hu : u = v
    · simp [hu]
    · have hrne : w.pool u = w.pool v → w.rank u ≠ w.rank v :=
        fun h hr ↦ hu (hw.eq_of_pool_eq_of_rank_eq h hr)
      have h1 := hw.one_le_rank u
      have h2 := hw.one_le_rank v
      simp only [insertTask, hu, ↓reduceIte]
      by_cases hvc : w.pool v = c
      · by_cases hpc : w.pool u = c
        · have hne := hrne (hpc.trans hvc.symm)
          simp only [hvc, hpc, ↓reduceIte]
          split_ifs <;> omega
        · simp [hvc, hpc]
      · by_cases hpv : w.pool u = w.pool v
        · have hne := hrne hpv
          simp only [hvc, hpv, ↓reduceIte, Ne.symm hvc]
          split_ifs <;> omega
        · by_cases hpc : w.pool u = c
          · simp only [hvc, hpc, ↓reduceIte, Ne.symm hvc]
            split_ifs <;> omega
          · simp [hvc, hpv, hpc, Ne.symm hvc]

/-- Reversing an insertion move yields a valid `IsInsertMove`. -/
theorem isInsertMove_symm [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) (v : V) (c : C)
    (k : ℕ) :
    IsInsertMove P (insertTask w v c k) v (w.pool v) (w.rank v) := by
  refine ⟨hw.compatible v, hw.one_le_rank v, ?_⟩
  rw [insertTask_pool, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, poolCount_insertTask]
  by_cases hvc : w.pool v = c
  · simpa [hvc] using hw.rank_le_poolCount v
  · have h1 := hw.one_le_rank v
    have h2 := hw.rank_le_poolCount v
    simp only [hvc, ↓reduceIte, Ne.symm hvc]
    omega

/-- Insertion neighborhood `N(w) ⊂ B_f(P)` of a schedule order `w`: all feasible schedule orders
obtained from `w` by inserting one task at a valid rank in a compatible pool. -/
@[expose] def insertNeighborhood [Fintype V] [DecidableEq V] [DecidableEq C] (P : Problem V C r)
    (w : ScheduleOrder V C) : Set (ScheduleOrder V C) :=
  {w' | IsFeasibleOrder P w' ∧ ∃ v c k, IsInsertMove P w v c k ∧ w' = insertTask w v c k}

lemma insertNeighborhood_def [Fintype V] [DecidableEq V] [DecidableEq C] (P : Problem V C r)
    (w : ScheduleOrder V C) :
    insertNeighborhood P w =
      {w' | IsFeasibleOrder P w' ∧ ∃ v c k, IsInsertMove P w v c k ∧ w' = insertTask w v c k} :=
  rfl

@[simp, grind =] theorem mem_insertNeighborhood [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {w w' : ScheduleOrder V C} :
    w' ∈ insertNeighborhood P w ↔
      IsFeasibleOrder P w' ∧ ∃ v c k, IsInsertMove P w v c k ∧ w' = insertTask w v c k := .rfl

/-- Every feasible schedule order belongs to its own insertion neighborhood when `V` is nonempty. -/
theorem mem_insertNeighborhood_self [Fintype V] [DecidableEq V] [DecidableEq C] [Nonempty V]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsFeasibleOrder P w) :
    w ∈ insertNeighborhood P w := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨hw, v, w.pool v, w.rank v,
    ⟨hw.isScheduleOrder.compatible v, hw.isScheduleOrder.one_le_rank v,
      by simp [hw.isScheduleOrder.rank_le_poolCount v]⟩,
    (insertTask_self w v).symm⟩

/-- Symmetry of `insertNeighborhood` on feasible schedule orders. -/
theorem insertNeighborhood_symm [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {w₁ w₂ : ScheduleOrder V C} (hw₁ : IsFeasibleOrder P w₁)
    (hmem : w₂ ∈ insertNeighborhood P w₁) :
    w₁ ∈ insertNeighborhood P w₂ := by
  rcases hmem with ⟨_, v, c, k, _, rfl⟩
  exact ⟨hw₁, v, w₁.pool v, w₁.rank v, isInsertMove_symm hw₁.isScheduleOrder v c k,
    (insertTask_cancel hw₁.isScheduleOrder v c k).symm⟩

end InsertionMoves

section SinkMovementAndReduction

variable {V C : Type*} {r : ℕ}

private lemma sink_not_transGen_left {D : Digraph V} {v₀ : V} (hsink : D.IsSink v₀) :
    ∀ {x y : V}, Relation.TransGen D.Adj x y → x ≠ v₀ := by
  intro x y h
  induction h with
  | single hadj => exact fun heq ↦ hsink.not_adj _ (heq ▸ hadj)
  | tail _ _ ih => exact ih

private lemma isAcyclic_of_sink_agree {D₁ D₂ : Digraph V} {v₀ : V}
    (hsink : D₁.IsSink v₀) (hagree : ∀ u₁ u₂ : V, u₁ ≠ v₀ → u₂ ≠ v₀ → D₁.Adj u₁ u₂ → D₂.Adj u₁ u₂)
    (hacyc₂ : D₂.IsAcyclic) : D₁.IsAcyclic := by
  have hnot : ∀ {a b : V}, D₁.Adj a b → a ≠ v₀ :=
    fun hadj heq ↦ hsink.not_adj _ (heq ▸ hadj)
  have hmap : ∀ {x y : V}, Relation.TransGen D₁.Adj x y → y ≠ v₀ →
      Relation.TransGen D₂.Adj x y := by
    intro x y h
    induction h with
    | single hadj =>
      intro hz
      exact .single (hagree _ _ (hnot hadj) hz hadj)
    | tail _ hzb ih =>
      intro hb
      have hz := hnot hzb
      exact (ih hz).tail (hagree _ _ hz hb hzb)
  intro v hvv
  exact hacyc₂ v (hmap hvv (sink_not_transGen_left hsink hvv))

/-- Move task `v` to the last rank of pool `c` in `w`. -/
@[expose] def insertAtPoolEnd [Fintype V] [DecidableEq V] [DecidableEq C] (w : ScheduleOrder V C)
    (v : V) (c : C) : ScheduleOrder V C :=
  insertTask w v c (poolCount w c + if w.pool v = c then 0 else 1)

lemma insertAtPoolEnd_def [Fintype V] [DecidableEq V] [DecidableEq C] (w : ScheduleOrder V C)
    (v : V) (c : C) :
    insertAtPoolEnd w v c = insertTask w v c (poolCount w c + if w.pool v = c then 0 else 1) :=
  rfl

@[simp] theorem insertAtPoolEnd_pool [Fintype V] [DecidableEq V] [DecidableEq C]
    (w : ScheduleOrder V C) (v : V) (c : C) (u : V) :
    (insertAtPoolEnd w v c).pool u = if u = v then c else w.pool u := rfl

@[simp] theorem insertAtPoolEnd_rank_self [Fintype V] [DecidableEq V] [DecidableEq C]
    (w : ScheduleOrder V C) (v : V) (c : C) :
    (insertAtPoolEnd w v c).rank v = poolCount w c + if w.pool v = c then 0 else 1 := by
  simp [insertAtPoolEnd]

theorem insertAtPoolEnd_rank_eq_poolCount [Fintype V] [DecidableEq V] [DecidableEq C]
    (w : ScheduleOrder V C) (v : V) (c : C) :
    (insertAtPoolEnd w v c).rank v = poolCount (insertAtPoolEnd w v c) c := by
  rw [insertAtPoolEnd_rank_self, insertAtPoolEnd_def, poolCount_insertTask]
  by_cases h : w.pool v = c <;> simp [h]

/-- Moving a task to the end of a compatible pool is a valid insertion move. -/
theorem isInsertMove_insertAtPoolEnd [Fintype V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) {v : V} {c : C}
    (hcomp : IsActionCompatible P (v, c)) :
    IsInsertMove P w v c (poolCount w c + if w.pool v = c then 0 else 1) := by
  refine ⟨hcomp, ?_, le_rfl⟩
  by_cases hvc : w.pool v = c
  · have h1 := hw.one_le_rank v
    have h2 := hw.rank_le_poolCount v
    rw [hvc] at h2
    simp [hvc]; omega
  · simp [hvc]

/-- Moving a DAG sink `v₀` to the end of any compatible pool `c` preserves feasibility of `w` and
produces a neighbor in `insertNeighborhood P w`. -/
theorem isFeasibleOrder_insertAtPoolEnd_of_isSink [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsFeasibleOrder P w) {v₀ : V}
    (hsink : P.dag.IsSink v₀) {c : C} (hcomp : IsActionCompatible P (v₀, c)) :
    IsFeasibleOrder P (insertAtPoolEnd w v₀ c) := by
  have hins := isInsertMove_insertAtPoolEnd hw.isScheduleOrder hcomp
  have hw' : IsScheduleOrder P (insertAtPoolEnd w v₀ c) :=
    isScheduleOrder_insertTask hw.isScheduleOrder hins
  refine ⟨hw', isAcyclic_of_sink_agree (v₀ := v₀) (D₂ := augmentedDigraph P w) ?_ ?_ hw.isAcyclic⟩
  · rw [Digraph.isSink_iff]
    rintro u (hdag | ⟨hp, hr⟩)
    · exact hsink.not_adj u hdag
    · have hpu : (insertAtPoolEnd w v₀ c).pool u = c := by simpa using hp.symm
      have hru := hw'.rank_le_poolCount u
      rw [hpu, ← insertAtPoolEnd_rank_eq_poolCount w v₀ c] at hru
      omega
  · intro u₁ u₂ hu₁ hu₂
    simp only [augmentedDigraph_adj, insertAtPoolEnd_def,
      poolOrderRel_insertTask_iff hw.isScheduleOrder v₀ c _ hu₁ hu₂]
    exact id

theorem insertAtPoolEnd_mem_insertNeighborhood [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsFeasibleOrder P w) {v₀ : V}
    (hsink : P.dag.IsSink v₀) {c : C} (hcomp : IsActionCompatible P (v₀, c)) :
    insertAtPoolEnd w v₀ c ∈ insertNeighborhood P w :=
  ⟨isFeasibleOrder_insertAtPoolEnd_of_isSink hw hsink hcomp,
    v₀, c, poolCount w c + if w.pool v₀ = c then 0 else 1,
    isInsertMove_insertAtPoolEnd hw.isScheduleOrder hcomp, rfl⟩

/-- Induced subproblem on `V \ {v₀}` obtained by deleting task `v₀`. -/
@[expose] def eraseTask (P : Problem V C r) (v₀ : V) : Problem {u : V // u ≠ v₀} C r where
  dag := P.dag.induce {u : V | u ≠ v₀}
  baseTime u := P.baseTime u.1
  demand u := P.demand u.1
  capacity := P.capacity
  compat u := P.compat u.1

lemma eraseTask_def (P : Problem V C r) (v₀ : V) :
    eraseTask P v₀ =
      { dag := P.dag.induce {u : V | u ≠ v₀}
        baseTime := fun u ↦ P.baseTime u.1
        demand := fun u ↦ P.demand u.1
        capacity := P.capacity
        compat := fun u ↦ P.compat u.1 } := rfl

@[simp, grind =] theorem eraseTask_dag_adj (P : Problem V C r) (v₀ : V)
    (u₁ u₂ : {u : V // u ≠ v₀}) :
    (eraseTask P v₀).dag.Adj u₁ u₂ ↔ P.dag.Adj u₁.1 u₂.1 :=
  Digraph.induce_adj

theorem eraseTask_isActionCompatible (P : Problem V C r) (v₀ : V)
    (u : {u : V // u ≠ v₀}) (c : C) :
    IsActionCompatible (eraseTask P v₀) (u, c) ↔ IsActionCompatible P (u.1, c) := .rfl

/-- Deleting a task preserves well-formedness of a scheduling instance. -/
theorem eraseTask_isWellFormed {P : Problem V C r} (hP : P.IsWellFormed) (v₀ : V) :
    (eraseTask P v₀).IsWellFormed :=
  ⟨hP.isAcyclic.induce _, fun u ↦ hP.baseTime_pos u.1,
    fun u l ↦ hP.demand_nonneg u.1 l, hP.capacity_nonneg, fun u c ↦ hP.compat_nonneg u.1 c⟩

/-- Restriction of a schedule order `w` to `V \ {v₀}`. -/
@[expose] def restrictOrder (w : ScheduleOrder V C) (v₀ : V) :
    ScheduleOrder {u : V // u ≠ v₀} C where
  pool u := w.pool u.1
  rank u := w.rank u.1

lemma restrictOrder_def (w : ScheduleOrder V C) (v₀ : V) :
    restrictOrder w v₀ = { pool := fun u ↦ w.pool u.1, rank := fun u ↦ w.rank u.1 } := rfl

@[simp, grind =] theorem restrictOrder_pool (w : ScheduleOrder V C) (v₀ : V)
    (u : {u : V // u ≠ v₀}) : (restrictOrder w v₀).pool u = w.pool u.1 := rfl

@[simp, grind =] theorem restrictOrder_rank (w : ScheduleOrder V C) (v₀ : V)
    (u : {u : V // u ≠ v₀}) : (restrictOrder w v₀).rank u = w.rank u.1 := rfl

private lemma image_filter_restrictOrder [Fintype V] [DecidableEq V] [DecidableEq C]
    (w : ScheduleOrder V C) (v₀ : V) (c : C) :
    (Finset.univ.filter fun u : {u : V // u ≠ v₀} ↦ (restrictOrder w v₀).pool u = c).image
        Subtype.val =
      if w.pool v₀ = c then (Finset.univ.filter fun u : V ↦ w.pool u = c).erase v₀
      else Finset.univ.filter fun u : V ↦ w.pool u = c := by
  ext u
  rw [Finset.mem_image]
  split_ifs with hpc
  · rw [Finset.mem_erase, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, hz⟩, hp, rfl⟩
      rw [Finset.mem_filter, restrictOrder_pool] at hp
      exact ⟨hz, Finset.mem_univ _, hp.2⟩
    · rintro ⟨hu, _, hp⟩
      exact ⟨⟨u, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  · rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, hz⟩, hp, rfl⟩
      rw [Finset.mem_filter, restrictOrder_pool] at hp
      exact ⟨Finset.mem_univ _, hp.2⟩
    · rintro ⟨_, hp⟩
      exact ⟨⟨u, fun h ↦ hpc (h ▸ hp)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩

private theorem poolCount_restrictOrder [Fintype V] [DecidableEq V] [DecidableEq C]
    (w : ScheduleOrder V C) (v₀ : V) (c : C) :
    poolCount (restrictOrder w v₀) c =
      if w.pool v₀ = c then poolCount w c - 1 else poolCount w c := by
  let S' := Finset.univ.filter fun u : {u : V // u ≠ v₀} ↦ (restrictOrder w v₀).pool u = c
  rw [poolCount_def, ← Finset.card_image_of_injective S' Subtype.val_injective,
    image_filter_restrictOrder]
  split_ifs with hpc
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hpc⟩), poolCount_def]
  · rfl

/-- When task `v₀` sits at the last rank of its pool in a feasible schedule order `w`, restricting
`w` to `V \ {v₀}` yields a feasible schedule order for `eraseTask P v₀`. -/
theorem isFeasibleOrder_restrictOrder [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsFeasibleOrder P w) {v₀ : V}
    (hend : w.rank v₀ = poolCount w (w.pool v₀)) :
    IsFeasibleOrder (eraseTask P v₀) (restrictOrder w v₀) := by
  refine ⟨⟨fun u ↦ hw.isScheduleOrder.compatible u.1, fun c ↦ ?_⟩, ?_⟩
  · rw [poolCount_restrictOrder]
    let S' := Finset.univ.filter fun u : {u : V // u ≠ v₀} ↦ (restrictOrder w v₀).pool u = c
    let S := Finset.univ.filter fun u : V ↦ w.pool u = c
    have hrank_img : Finset.image (restrictOrder w v₀).rank S' =
        Finset.image w.rank (S'.image Subtype.val) := by
      rw [Finset.image_image]; rfl
    rw [hrank_img, image_filter_restrictOrder]
    split_ifs with hpc
    · have her : Finset.image w.rank (S.erase v₀) = (Finset.image w.rank S).erase (w.rank v₀) := by
        ext m
        simp only [Finset.mem_image, Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine ⟨?_, ?_⟩
        · rintro ⟨u, ⟨huv, hpu⟩, rfl⟩
          exact ⟨fun hr ↦ huv (hw.isScheduleOrder.eq_of_pool_eq_of_rank_eq (hpu.trans hpc.symm) hr),
            ⟨u, hpu, rfl⟩⟩
        · rintro ⟨hmne, u, hpu, rfl⟩
          exact ⟨u, ⟨fun h ↦ hmne (congrArg w.rank h), hpu⟩, rfl⟩
      change Finset.image w.rank (S.erase v₀) = Finset.Icc 1 (poolCount w c - 1)
      rw [her, hw.isScheduleOrder.image_rank_eq c, hend, hpc]
      ext m
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    · exact hw.isScheduleOrder.image_rank_eq c
  · rw [Digraph.isAcyclic_iff]
    intro v hvv
    have hmap : ∀ {x y : {u : V // u ≠ v₀}},
        Relation.TransGen (augmentedDigraph (eraseTask P v₀) (restrictOrder w v₀)).Adj x y →
        Relation.TransGen (augmentedDigraph P w).Adj x.1 y.1 := by
      intro x y h
      induction h with
      | single hadj =>
        refine .single ?_
        rcases hadj with hdag | hpool
        · exact .inl ((eraseTask_dag_adj P v₀ _ _).mp hdag)
        · exact .inr hpool
      | tail _ hadj ih =>
        refine ih.tail ?_
        rcases hadj with hdag | hpool
        · exact .inl ((eraseTask_dag_adj P v₀ _ _).mp hdag)
        · exact .inr hpool
    exact hw.isAcyclic.not_transGen_self v.1 (hmap hvv)

/-- Lift a schedule order on `V \ {v₀}` back to `V` by placing `v₀` at the end of pool `c₀`. -/
@[expose] def liftOrder [Fintype V] [DecidableEq V] [DecidableEq C] (v₀ : V) (c₀ : C)
    (wbar : ScheduleOrder {u : V // u ≠ v₀} C) : ScheduleOrder V C where
  pool u := if h : u = v₀ then c₀ else wbar.pool ⟨u, h⟩
  rank u := if h : u = v₀ then poolCount wbar c₀ + 1 else wbar.rank ⟨u, h⟩

lemma liftOrder_def [Fintype V] [DecidableEq V] [DecidableEq C] (v₀ : V) (c₀ : C)
    (wbar : ScheduleOrder {u : V // u ≠ v₀} C) :
    liftOrder v₀ c₀ wbar =
      { pool := fun u ↦ if h : u = v₀ then c₀ else wbar.pool ⟨u, h⟩
        rank := fun u ↦ if h : u = v₀ then poolCount wbar c₀ + 1 else wbar.rank ⟨u, h⟩ } := rfl

@[simp] theorem liftOrder_pool_self [Fintype V] [DecidableEq V] [DecidableEq C]
    (v₀ : V) (c₀ : C) (wbar : ScheduleOrder {u : V // u ≠ v₀} C) :
    (liftOrder v₀ c₀ wbar).pool v₀ = c₀ := by
  simp [liftOrder]

@[simp] theorem liftOrder_pool_coe [Fintype V] [DecidableEq V] [DecidableEq C]
    (v₀ : V) (c₀ : C) (wbar : ScheduleOrder {u : V // u ≠ v₀} C) (u : {u : V // u ≠ v₀}) :
    (liftOrder v₀ c₀ wbar).pool u.1 = wbar.pool u := by
  simp [liftOrder, u.2]

@[simp] theorem liftOrder_rank_self [Fintype V] [DecidableEq V] [DecidableEq C]
    (v₀ : V) (c₀ : C) (wbar : ScheduleOrder {u : V // u ≠ v₀} C) :
    (liftOrder v₀ c₀ wbar).rank v₀ = poolCount wbar c₀ + 1 := by
  simp [liftOrder]

@[simp] theorem liftOrder_rank_coe [Fintype V] [DecidableEq V] [DecidableEq C]
    (v₀ : V) (c₀ : C) (wbar : ScheduleOrder {u : V // u ≠ v₀} C) (u : {u : V // u ≠ v₀}) :
    (liftOrder v₀ c₀ wbar).rank u.1 = wbar.rank u := by
  simp [liftOrder, u.2]

theorem poolCount_liftOrder [Fintype V] [DecidableEq V] [DecidableEq C]
    (v₀ : V) (c₀ : C) (wbar : ScheduleOrder {u : V // u ≠ v₀} C) (c : C) :
    poolCount (liftOrder v₀ c₀ wbar) c = poolCount wbar c + if c = c₀ then 1 else 0 := by
  let Sbar := Finset.univ.filter fun u : {u : V // u ≠ v₀} ↦ wbar.pool u = c
  let S := Finset.univ.filter fun u : V ↦ (liftOrder v₀ c₀ wbar).pool u = c
  have hSbar : Sbar.image Subtype.val =
      if c = c₀ then S.erase v₀ else S := by
    ext u
    simp only [Sbar, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hcc₀
    · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨z, hz⟩, hp, rfl⟩; exact ⟨hz, by simpa [liftOrder, hz] using hp⟩
      · rintro ⟨hu, hp⟩; exact ⟨⟨u, hu⟩, by simpa [liftOrder, hu] using hp, rfl⟩
    · refine ⟨?_, ?_⟩
      · rintro ⟨⟨z, hz⟩, hp, rfl⟩; simpa [liftOrder, hz] using hp
      · intro hp
        have hu : u ≠ v₀ := fun h ↦ by
          have hp' : (liftOrder v₀ c₀ wbar).pool u = c := (Finset.mem_filter.mp hp).2
          rw [h, liftOrder_pool_self] at hp'
          exact hcc₀ hp'.symm
        exact ⟨⟨u, hu⟩, by simpa [liftOrder, hu] using hp, rfl⟩
  rw [poolCount_def, poolCount_def, ← Finset.card_image_of_injective Sbar Subtype.val_injective,
    hSbar]
  split_ifs with hcc₀
  · have hv₀ : v₀ ∈ S := by
      dsimp only [S]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hcc₀]⟩
    have hc_er := Finset.card_erase_add_one hv₀
    change S.card = (S.erase v₀).card + 1
    omega
  · change S.card = S.card + 0
    omega

/-- Lifting a feasible order on `V \ {v₀}` by placing a DAG sink `v₀` at the end of a compatible
pool `c₀` yields a feasible schedule order on `V`. -/
theorem isFeasibleOrder_liftOrder [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {v₀ : V} (hsink : P.dag.IsSink v₀) {c₀ : C}
    (hcomp : IsActionCompatible P (v₀, c₀)) {wbar : ScheduleOrder {u : V // u ≠ v₀} C}
    (hwbar : IsFeasibleOrder (eraseTask P v₀) wbar) :
    IsFeasibleOrder P (liftOrder v₀ c₀ wbar) := by
  have hw : IsScheduleOrder P (liftOrder v₀ c₀ wbar) := by
    refine ⟨fun u ↦ ?_, fun c ↦ ?_⟩
    · by_cases hu : u = v₀
      · subst hu; simpa using hcomp
      · rw [liftOrder_pool_coe (u := ⟨u, hu⟩)]
        exact (eraseTask_isActionCompatible P v₀ ⟨u, hu⟩ _).mp
          (hwbar.isScheduleOrder.compatible ⟨u, hu⟩)
    · rw [poolCount_liftOrder]
      let Sbar := Finset.univ.filter fun u : {u : V // u ≠ v₀} ↦ wbar.pool u = c
      let S := Finset.univ.filter fun u : V ↦ (liftOrder v₀ c₀ wbar).pool u = c
      have hrank_bar : Finset.image (liftOrder v₀ c₀ wbar).rank (Sbar.image Subtype.val) =
          Finset.Icc 1 (poolCount wbar c) := by
        rw [Finset.image_image]
        have hcongr : Finset.image ((liftOrder v₀ c₀ wbar).rank ∘ Subtype.val) Sbar =
            Finset.image wbar.rank Sbar := Finset.image_congr fun u _ ↦ by simp
        rw [hcongr, hwbar.isScheduleOrder.image_rank_eq c]
      by_cases hcc₀ : c = c₀
      · subst hcc₀
        have hS : S = insert v₀ (Sbar.image Subtype.val) := by
          ext u
          simp only [S, Sbar, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image]
          by_cases hu : u = v₀
          · simp [hu]
          · simp [hu, liftOrder]
        change Finset.image (liftOrder v₀ c wbar).rank S =
          Finset.Icc 1 (poolCount wbar c + if c = c then 1 else 0)
        simp only [↓reduceIte]
        rw [hS, Finset.image_insert, hrank_bar, liftOrder_rank_self]
        ext m
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      · have hS : S = Sbar.image Subtype.val := by
          ext u
          simp only [S, Sbar, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          by_cases hu : u = v₀
          · simp [hu, Ne.symm hcc₀]
          · simp [hu, liftOrder]
        change Finset.image (liftOrder v₀ c₀ wbar).rank S =
          Finset.Icc 1 (poolCount wbar c + if c = c₀ then 1 else 0)
        rw [hS, hrank_bar]
        simp [hcc₀]
  refine ⟨hw, ?_⟩
  have hsink_aug : (augmentedDigraph P (liftOrder v₀ c₀ wbar)).IsSink v₀ := by
    rw [Digraph.isSink_iff]
    rintro u (hdag | ⟨hp, hr⟩)
    · exact hsink.not_adj u hdag
    · have hpu : (liftOrder v₀ c₀ wbar).pool u = c₀ := by simpa using hp.symm
      have hle := hw.rank_le_poolCount u
      rw [hpu, poolCount_liftOrder, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hle
      rw [liftOrder_rank_self] at hr
      omega
  have hnot_aug : ∀ {a b : V}, (augmentedDigraph P (liftOrder v₀ c₀ wbar)).Adj a b → a ≠ v₀ :=
    fun hadj heq ↦ hsink_aug.not_adj _ (heq ▸ hadj)
  have hmap : ∀ {x y : V},
      Relation.TransGen (augmentedDigraph P (liftOrder v₀ c₀ wbar)).Adj x y →
      ∀ (hx : x ≠ v₀) (hy : y ≠ v₀),
      Relation.TransGen (augmentedDigraph (eraseTask P v₀) wbar).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y h
    induction h with
    | single hadj =>
      intro hx hy
      refine .single ?_
      rcases hadj with hdag | ⟨hp, hr⟩
      · exact .inl ((eraseTask_dag_adj P v₀ ⟨_, hx⟩ ⟨_, hy⟩).mpr hdag)
      · exact .inr ⟨by simpa [liftOrder, hx, hy] using hp, by simpa [liftOrder, hx, hy] using hr⟩
    | tail _ hzb ih =>
      intro hx hb
      have hz := hnot_aug hzb
      refine (ih hx hz).tail ?_
      rcases hzb with hdag | ⟨hp, hr⟩
      · exact .inl ((eraseTask_dag_adj P v₀ ⟨_, hz⟩ ⟨_, hb⟩).mpr hdag)
      · exact .inr ⟨by simpa [liftOrder, hz, hb] using hp, by simpa [liftOrder, hz, hb] using hr⟩
  intro v hvv
  have hv : v ≠ v₀ := sink_not_transGen_left hsink_aug hvv
  exact hwbar.isAcyclic ⟨v, hv⟩ (hmap hvv hv hv)

theorem liftOrder_restrictOrder [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hw : IsScheduleOrder P w) {v₀ : V}
    (hend : w.rank v₀ = poolCount w (w.pool v₀)) :
    liftOrder v₀ (w.pool v₀) (restrictOrder w v₀) = w := by
  ext u
  · by_cases hu : u = v₀ <;> simp [liftOrder, hu]
  · by_cases hu : u = v₀
    · subst hu
      rw [liftOrder_rank_self, poolCount_restrictOrder, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        hend]
      have h1 := hw.one_le_rank u
      have h2 := hw.rank_le_poolCount u
      omega
    · simp [liftOrder, hu]

theorem insertAtPoolEnd_liftOrder_restrictOrder [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {w' : ScheduleOrder V C} (hw' : IsScheduleOrder P w') {v₀ : V} (c₀ : C)
    (hend : w'.rank v₀ = poolCount w' (w'.pool v₀)) :
    insertAtPoolEnd (liftOrder v₀ c₀ (restrictOrder w' v₀)) v₀ (w'.pool v₀) = w' := by
  have h1 := hw'.one_le_rank v₀
  have h2 := hw'.rank_le_poolCount v₀
  have hcnt_self :
      poolCount (restrictOrder w' v₀) (w'.pool v₀) = poolCount w' (w'.pool v₀) - 1 := by
    rw [poolCount_restrictOrder, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hwL_cnt : poolCount (liftOrder v₀ c₀ (restrictOrder w' v₀)) (w'.pool v₀) +
      (if c₀ = w'.pool v₀ then 0 else 1) = poolCount w' (w'.pool v₀) := by
    rw [poolCount_liftOrder, hcnt_self]
    by_cases hc : c₀ = w'.pool v₀
    · simp [hc]; omega
    · simp [hc, Ne.symm hc]; omega
  ext u
  · rcases eq_or_ne u v₀ with rfl | hu
    · simp
    · simp [hu, liftOrder_pool_coe (u := ⟨u, hu⟩)]
  · rcases eq_or_ne u v₀ with rfl | hu
    · rw [insertAtPoolEnd_rank_self, liftOrder_pool_self]
      exact hwL_cnt.trans hend.symm
    · have hpu : (liftOrder v₀ c₀ (restrictOrder w' v₀)).pool u = w'.pool u :=
        liftOrder_pool_coe v₀ c₀ (restrictOrder w' v₀) ⟨u, hu⟩
      have hru : (liftOrder v₀ c₀ (restrictOrder w' v₀)).rank u = w'.rank u :=
        liftOrder_rank_coe v₀ c₀ (restrictOrder w' v₀) ⟨u, hu⟩
      have hne : w'.pool u = w'.pool v₀ → w'.rank u ≠ w'.rank v₀ :=
        fun h hr ↦ hu (hw'.eq_of_pool_eq_of_rank_eq h hr)
      have hu_le : w'.rank u ≤ poolCount w' (w'.pool u) := hw'.rank_le_poolCount u
      have hcnt_c₀ : poolCount (restrictOrder w' v₀) c₀ =
          if w'.pool v₀ = c₀ then poolCount w' c₀ - 1 else poolCount w' c₀ :=
        poolCount_restrictOrder w' v₀ c₀
      have hwL_r₀ : (liftOrder v₀ c₀ (restrictOrder w' v₀)).rank v₀ =
          poolCount (restrictOrder w' v₀) c₀ + 1 := liftOrder_rank_self _ _ _
      rw [insertAtPoolEnd_def, insertTask_def]
      dsimp only
      simp only [hu, ↓reduceIte, hpu, hru, liftOrder_pool_self, hwL_r₀, hcnt_c₀]
      by_cases hc : c₀ = w'.pool v₀
      · subst hc
        simp only [↓reduceIte] at hwL_cnt ⊢
        by_cases huc : w'.pool u = w'.pool v₀
        · rw [huc] at hu_le
          have hne' := hne huc
          simp only [huc, ↓reduceIte]
          split_ifs <;> omega
        · simp only [huc, ↓reduceIte]
      · simp only [hc, Ne.symm hc, ↓reduceIte] at hwL_cnt ⊢
        by_cases huc₀ : w'.pool u = c₀
        · rw [huc₀] at hu_le
          simp only [huc₀, ↓reduceIte]
          split_ifs <;> omega
        · by_cases huc : w'.pool u = w'.pool v₀
          · rw [huc] at hu_le
            have hne' := hne huc
            simp only [huc, Ne.symm hc, ↓reduceIte]
            split_ifs <;> omega
          · simp only [huc₀, huc, ↓reduceIte]

/-- Lifting preserves insertion neighborhood steps from `V \ {v₀}` back to `V`. -/
theorem liftOrder_mem_insertNeighborhood [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {v₀ : V} (hsink : P.dag.IsSink v₀) {c₀ : C}
    (hcomp : IsActionCompatible P (v₀, c₀)) {wbar₁ wbar₂ : ScheduleOrder {u : V // u ≠ v₀} C}
    (hwbar₁ : IsFeasibleOrder (eraseTask P v₀) wbar₁)
    (hmem : wbar₂ ∈ insertNeighborhood (eraseTask P v₀) wbar₁) :
    liftOrder v₀ c₀ wbar₂ ∈ insertNeighborhood P (liftOrder v₀ c₀ wbar₁) := by
  rcases hmem with ⟨hwbar₂, v, c, k, hins, rfl⟩
  refine ⟨isFeasibleOrder_liftOrder hsink hcomp hwbar₂, v.1, c, k, ?_, ?_⟩
  · refine ⟨hins.1, hins.2.1, ?_⟩
    have hcnt := poolCount_liftOrder v₀ c₀ wbar₁ c
    have hle := hins.2.2
    rw [liftOrder_pool_coe, hcnt]
    split_ifs at hle ⊢ <;> omega
  · have hcnt_eq := poolCount_insertTask wbar₁ v c k c₀
    have hv1 : wbar₁.rank v ≥ 1 := hwbar₁.isScheduleOrder.one_le_rank v
    have hv2 : wbar₁.rank v ≤ poolCount wbar₁ (wbar₁.pool v) :=
      hwbar₁.isScheduleOrder.rank_le_poolCount v
    have hk1 := hins.2.1
    have hk2 := hins.2.2
    ext u
    · rcases eq_or_ne u v₀ with rfl | huv₀
      · simp [Ne.symm v.2]
      · rcases eq_or_ne u v.1 with rfl | huv
        · simp
        · have huv' : (⟨u, huv₀⟩ : {z : V // z ≠ v₀}) ≠ v :=
            fun h ↦ huv (congrArg Subtype.val h)
          rw [liftOrder_pool_coe v₀ c₀ _ ⟨u, huv₀⟩, insertTask_pool, insertTask_pool,
            liftOrder_pool_coe v₀ c₀ _ ⟨u, huv₀⟩]
          simp [huv, huv']
    · rcases eq_or_ne u v₀ with rfl | huv₀
      · have hvne : u ≠ v.1 := Ne.symm v.2
        have hvp : (liftOrder u c₀ wbar₁).pool v.1 = wbar₁.pool v :=
          liftOrder_pool_coe u c₀ wbar₁ v
        have hvr : (liftOrder u c₀ wbar₁).rank v.1 = wbar₁.rank v :=
          liftOrder_rank_coe u c₀ wbar₁ v
        rw [liftOrder_rank_self, hcnt_eq, insertTask_def]
        dsimp only
        rw [ite_eq_right_iff.mpr fun h ↦ (hvne h).elim]
        simp only [liftOrder_pool_self, liftOrder_rank_self, hvp, hvr]
        by_cases hvc : wbar₁.pool v = c
        · by_cases hc₀ : c₀ = c
          · simp only [hvc, hc₀, ↓reduceIte]
            simp only [hvc, ↓reduceIte] at hv2 hk2
            split_ifs <;> omega
          · simp only [hvc, hc₀, ↓reduceIte]
        · by_cases hc₀ : c₀ = c
          · simp only [hvc, hc₀, Ne.symm hvc, ↓reduceIte]
            simp only [hvc, ↓reduceIte] at hk2
            split_ifs; omega
          · by_cases hcv : c₀ = wbar₁.pool v
            · simp only [hvc, hcv, ↓reduceIte]
              split_ifs <;> omega
            · simp only [hvc, hc₀, hcv, ↓reduceIte]
      · rcases eq_or_ne u v.1 with rfl | huv
        · simp
        · have huv' : (⟨u, huv₀⟩ : {z : V // z ≠ v₀}) ≠ v := fun h ↦ huv (congrArg Subtype.val h)
          have hvp : (liftOrder v₀ c₀ wbar₁).pool v.1 = wbar₁.pool v :=
            liftOrder_pool_coe v₀ c₀ wbar₁ v
          have hvr : (liftOrder v₀ c₀ wbar₁).rank v.1 = wbar₁.rank v :=
            liftOrder_rank_coe v₀ c₀ wbar₁ v
          have hup : (liftOrder v₀ c₀ wbar₁).pool u = wbar₁.pool ⟨u, huv₀⟩ :=
            liftOrder_pool_coe v₀ c₀ wbar₁ ⟨u, huv₀⟩
          have hur : (liftOrder v₀ c₀ wbar₁).rank u = wbar₁.rank ⟨u, huv₀⟩ :=
            liftOrder_rank_coe v₀ c₀ wbar₁ ⟨u, huv₀⟩
          rw [liftOrder_rank_coe (u := ⟨u, huv₀⟩), insertTask_def, insertTask_def]
          dsimp only
          simp only [huv', huv, ↓reduceIte, hvp, hvr, hup, hur]

end SinkMovementAndReduction

section ConnectivityAndTheorem2

variable {V C : Type*} {r : ℕ}

private lemma isFeasibleOrder_of_reflTransGen [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {w w' : ScheduleOrder V C} (hw : IsFeasibleOrder P w)
    (h : Relation.ReflTransGen (fun w₁ w₂ ↦ w₂ ∈ insertNeighborhood P w₁) w w') :
    IsFeasibleOrder P w' := by
  induction h with
  | refl => exact hw
  | tail _ hstep _ => exact hstep.1

private lemma reflTransGen_liftOrder [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {v₀ : V} (hsink : P.dag.IsSink v₀) {c₀ : C}
    (hcomp : IsActionCompatible P (v₀, c₀)) {wbar wbar' : ScheduleOrder {u : V // u ≠ v₀} C}
    (hwbar : IsFeasibleOrder (eraseTask P v₀) wbar)
    (hrec : Relation.ReflTransGen
      (fun w₁ w₂ ↦ w₂ ∈ insertNeighborhood (eraseTask P v₀) w₁) wbar wbar') :
    Relation.ReflTransGen (fun w₁ w₂ ↦ w₂ ∈ insertNeighborhood P w₁)
      (liftOrder v₀ c₀ wbar) (liftOrder v₀ c₀ wbar') := by
  induction hrec with
  | refl => exact .refl
  | tail hprev hzb ih =>
    exact ih.tail (liftOrder_mem_insertNeighborhood hsink hcomp
      (isFeasibleOrder_of_reflTransGen hwbar hprev) hzb)

private lemma feasibleOrders_reflTransGen_insert_aux {C : Type*} [DecidableEq C] {r : ℕ} :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] {P : Problem V C r},
      P.IsWellFormed → Fintype.card V = n →
      ∀ {w w' : ScheduleOrder V C}, IsFeasibleOrder P w → IsFeasibleOrder P w' →
        Relation.ReflTransGen (fun w₁ w₂ ↦ w₂ ∈ insertNeighborhood P w₁) w w'
  | 0, V, _, _, P, _, hcard, w, w', _, _ => by
    have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have heq : w = w' := by ext v <;> exact isEmptyElim v
    rw [heq]
  | n + 1, V, _, _, P, hP, hcard, w, w', hw, hw' => by
    have hne : Nonempty V := Fintype.card_pos_iff.mp (hcard ▸ Nat.succ_pos n)
    obtain ⟨v₀, hsink⟩ := hP.isAcyclic.exists_isSink
    let wtilde := insertAtPoolEnd w v₀ (w.pool v₀)
    let wtilde' := insertAtPoolEnd w' v₀ (w'.pool v₀)
    have hstep_start : wtilde ∈ insertNeighborhood P w :=
      insertAtPoolEnd_mem_insertNeighborhood hw hsink (hw.isScheduleOrder.compatible v₀)
    have hstep_end_rev : wtilde' ∈ insertNeighborhood P w' :=
      insertAtPoolEnd_mem_insertNeighborhood hw' hsink (hw'.isScheduleOrder.compatible v₀)
    have hstep_end : w' ∈ insertNeighborhood P wtilde' :=
      insertNeighborhood_symm hw' hstep_end_rev
    have hwtilde : IsFeasibleOrder P wtilde := hstep_start.1
    have hwtilde' : IsFeasibleOrder P wtilde' := hstep_end_rev.1
    let wbar := restrictOrder wtilde v₀
    let wbar' := restrictOrder wtilde' v₀
    have hend_w : wtilde.rank v₀ = poolCount wtilde (wtilde.pool v₀) := by
      simpa [wtilde] using insertAtPoolEnd_rank_eq_poolCount w v₀ (w.pool v₀)
    have hend_w' : wtilde'.rank v₀ = poolCount wtilde' (wtilde'.pool v₀) := by
      simpa [wtilde'] using insertAtPoolEnd_rank_eq_poolCount w' v₀ (w'.pool v₀)
    have hwbar : IsFeasibleOrder (eraseTask P v₀) wbar :=
      isFeasibleOrder_restrictOrder hwtilde hend_w
    have hwbar' : IsFeasibleOrder (eraseTask P v₀) wbar' :=
      isFeasibleOrder_restrictOrder hwtilde' hend_w'
    have hcard' : Fintype.card {u : V // u ≠ v₀} = n := by
      have heq : (Finset.univ.filter fun u : V ↦ u ≠ v₀) = Finset.univ.erase v₀ := by
        ext u; simp
      rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem (Finset.mem_univ v₀),
        Finset.card_univ]
      omega
    have hrec := feasibleOrders_reflTransGen_insert_aux n (eraseTask_isWellFormed hP v₀) hcard'
      hwbar hwbar'
    have hcomp_w : IsActionCompatible P (v₀, wtilde.pool v₀) :=
      hwtilde.isScheduleOrder.compatible v₀
    have hlift := reflTransGen_liftOrder hsink hcomp_w hwbar hrec
    have hleft : liftOrder v₀ (wtilde.pool v₀) wbar = wtilde :=
      liftOrder_restrictOrder hwtilde.isScheduleOrder hend_w
    have hmid_step :
        wtilde' ∈ insertNeighborhood P (liftOrder v₀ (wtilde.pool v₀) wbar') := by
      refine ⟨hwtilde', v₀, wtilde'.pool v₀,
        poolCount (liftOrder v₀ (wtilde.pool v₀) wbar') (wtilde'.pool v₀) +
          if (liftOrder v₀ (wtilde.pool v₀) wbar').pool v₀ = wtilde'.pool v₀ then 0 else 1,
        ?_, ?_⟩
      · have hL := isFeasibleOrder_liftOrder hsink hcomp_w hwbar'
        exact isInsertMove_insertAtPoolEnd hL.isScheduleOrder
          (hwtilde'.isScheduleOrder.compatible v₀)
      · exact (insertAtPoolEnd_liftOrder_restrictOrder hwtilde'.isScheduleOrder
          (wtilde.pool v₀) hend_w').symm
    rw [hleft] at hlift
    let R : ScheduleOrder V C → ScheduleOrder V C → Prop :=
      fun w₁ w₂ ↦ w₂ ∈ insertNeighborhood P w₁
    exact ((Relation.ReflTransGen.single (r := R) hstep_start).trans hlift).trans
      ((Relation.ReflTransGen.single (r := R) hmid_step).trans
        (Relation.ReflTransGen.single (r := R) hstep_end))

/-- Reflexive-transitive connectivity of `B_f(P)` under task insertion moves. -/
theorem feasibleOrders_reflTransGen_insert [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} (hP : P.IsWellFormed) {w w' : ScheduleOrder V C}
    (hw : IsFeasibleOrder P w) (hw' : IsFeasibleOrder P w') :
    Relation.ReflTransGen (fun w₁ w₂ ↦ w₂ ∈ insertNeighborhood P w₁) w w' :=
  feasibleOrders_reflTransGen_insert_aux (Fintype.card V) hP rfl hw hw'

private lemma exists_fin_path_of_reflTransGen {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) :
    ∃ (m : ℕ) (f : Fin (m + 1) → α),
      f 0 = a ∧ f ⟨m, Nat.lt_succ_self m⟩ = b ∧ ∀ i : Fin m, R (f i.castSucc) (f i.succ) := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ a, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  | @tail c d _ hcd ih =>
    rcases ih with ⟨m, f, h0, hm, hstep⟩
    let g : Fin (m + 2) → α := fun i ↦ if h : i.1 < m + 1 then f ⟨i.1, h⟩ else d
    refine ⟨m + 1, g, ?_, ?_, fun i ↦ ?_⟩
    · dsimp only [g]
      split_ifs with hlt
      · have hzero : (⟨(0 : Fin (m + 2)).1, hlt⟩ : Fin (m + 1)) = 0 := by ext; simp
        rw [hzero, h0]
      · exfalso; simp at hlt
    · dsimp only [g]
      split_ifs with hlt
      · exact absurd hlt (Nat.lt_irrefl _)
      · rfl
    · dsimp only [g]
      by_cases hi : i.1 < m
      · split_ifs with h1 h2
        · have hcs : (⟨(i.castSucc).1, h1⟩ : Fin (m + 1)) = (⟨i.1, hi⟩ : Fin m).castSucc := by
            ext; simp [Fin.val_castSucc]
          have hsc : (⟨(i.succ).1, h2⟩ : Fin (m + 1)) = (⟨i.1, hi⟩ : Fin m).succ := by
            ext; simp [Fin.val_succ]
          rw [hcs, hsc]
          exact hstep ⟨i.1, hi⟩
        · exfalso; simp [Fin.val_succ] at h2; omega
        · exfalso; simp [Fin.val_castSucc] at h1; omega
        · exfalso; simp [Fin.val_castSucc] at h1; omega
      · have hieq : i.1 = m := by omega
        split_ifs with h1 h2
        · exfalso; simp [Fin.val_succ] at h2; omega
        · have heq : (⟨(i.castSucc).1, h1⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := by
            ext; simp [Fin.val_castSucc, hieq]
          rw [heq, hm]
          exact hcd
        · exfalso; simp [Fin.val_castSucc] at h1; omega
        · exfalso; simp [Fin.val_castSucc] at h1; omega

/-- **Theorem 2 (`\label{thm3}`, Step 1 — connectivity of $\mathcal{B}_f$)**: any two feasible
schedule orders `w, w' ∈ B_f(P)` are connected by a finite path of feasible schedule orders where
each consecutive pair is related by a single task insertion move. -/
theorem feasibleOrders_connected_under_insert [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} (hP : P.IsWellFormed) {w w' : ScheduleOrder V C}
    (hw : IsFeasibleOrder P w) (hw' : IsFeasibleOrder P w') :
    ∃ (m : ℕ) (ws : Fin (m + 1) → ScheduleOrder V C),
      ws 0 = w ∧ ws ⟨m, Nat.lt_succ_self m⟩ = w' ∧
      (∀ i : Fin (m + 1), IsFeasibleOrder P (ws i)) ∧
      (∀ i : Fin m, ws i.succ ∈ insertNeighborhood P (ws i.castSucc)) := by
  obtain ⟨m, ws, h0, hm, hstep⟩ :=
    exists_fin_path_of_reflTransGen (feasibleOrders_reflTransGen_insert hP hw hw')
  refine ⟨m, ws, h0, hm, fun i ↦ ?_, hstep⟩
  rcases i with ⟨_ | k, hk⟩
  · exact h0 ▸ hw
  · exact (hstep ⟨k, by omega⟩).1

private lemma pad_insert_path [Fintype V] [DecidableEq V] [DecidableEq C] [Nonempty V]
    {P : Problem V C r} {w w' : ScheduleOrder V C} {m : ℕ} {ws : Fin (m + 1) → ScheduleOrder V C}
    (h0 : ws 0 = w) (hm : ws ⟨m, Nat.lt_succ_self m⟩ = w')
    (hfeas : ∀ i : Fin (m + 1), IsFeasibleOrder P (ws i))
    (hstep : ∀ i : Fin m, ws i.succ ∈ insertNeighborhood P (ws i.castSucc)) :
    ∃ (m' : ℕ) (ws' : Fin (m' + 2) → ScheduleOrder V C),
      ws' 0 = w ∧ ws' ⟨m' + 1, Nat.lt_succ_self _⟩ = w' ∧
      (∀ i : Fin (m' + 2), IsFeasibleOrder P (ws' i)) ∧
      (∀ i : Fin (m' + 1), ws' i.succ ∈ insertNeighborhood P (ws' i.castSucc)) := by
  cases m with
  | zero =>
    refine ⟨0, fun _ ↦ w, rfl, h0.symm.trans hm, fun _ ↦ h0 ▸ hfeas 0, fun i ↦ ?_⟩
    exact mem_insertNeighborhood_self (h0 ▸ hfeas 0)
  | succ k =>
    exact ⟨k, ws, h0, hm, hfeas, hstep⟩

/-- **Theorem 2 (`\label{thm3}`, unconditional schedule-space reachability)**: starting from any
feasible schedule `x ∈ X(P)`, there exists an optimal feasible schedule `xStar` and a finite
sequence of feasible schedules `xs 0, ..., xs m` with `xs 0 = x`, `xs m = xStar`, and consecutive
extracted schedule orders linked by single insertion moves in `insertNeighborhood P`. -/
theorem exists_optimal_schedule_insert_path [Fintype V] [DecidableEq V] [DecidableEq C]
    [Finite C] [LinearOrder V] {P : Problem V C r} (hP : P.IsWellFormed)
    {x : Schedule V C} (hx : IsFeasibleSchedule P x) :
    ∃ (xStar : Schedule V C) (m : ℕ) (xs : Fin (m + 1) → Schedule V C),
      IsFeasibleSchedule P xStar ∧
      (∀ y : Schedule V C, IsFeasibleSchedule P y → makespan P xStar ≤ makespan P y) ∧
      xs 0 = x ∧ xs ⟨m, Nat.lt_succ_self m⟩ = xStar ∧
      (∀ i : Fin (m + 1), IsFeasibleSchedule P (xs i)) ∧
      (∀ i : Fin m,
        extractOrder (xs i.succ) ∈ insertNeighborhood P (extractOrder (xs i.castSucc))) := by
  obtain ⟨xStar, hxStar, hopt⟩ := exists_optimal_feasibleSchedule hP ⟨x, hx⟩
  by_cases hV : IsEmpty V
  · refine ⟨xStar, 0, fun _ ↦ x, hxStar, hopt, rfl, ?_, fun _ ↦ hx, fun i ↦ Fin.elim0 i⟩
    ext v <;> exact isEmptyElim v
  · have : Nonempty V := not_isEmpty_iff.mp hV
    have hw := isFeasibleOrder_extractOrder hP hx
    have hwStar := isFeasibleOrder_extractOrder hP hxStar
    obtain ⟨m0, ws0, h0, hm0, hfeas0, hstep0⟩ :=
      feasibleOrders_connected_under_insert hP hw hwStar
    obtain ⟨m, ws, h0', hm', hfeas', hstep'⟩ := pad_insert_path h0 hm0 hfeas0 hstep0
    let pick :
        ∀ i : Fin (m + 2), {y : Schedule V C // IsFeasibleSchedule P y ∧ extractOrder y = ws i} :=
      fun i ↦
        let hex := (isFeasibleOrder_iff_exists_schedule hP).mp (hfeas' i)
        ⟨Classical.choose hex, Classical.choose_spec hex⟩
    let xs : Fin (m + 2) → Schedule V C := fun i ↦
      if i.1 = 0 then x
      else if i.1 = m + 1 then xStar
      else (pick i).1
    have hxs_feas : ∀ i : Fin (m + 2), IsFeasibleSchedule P (xs i) := by
      intro i
      dsimp only [xs]
      split_ifs with hzero hlast
      · exact hx
      · exact hxStar
      · exact (pick i).2.1
    have hxs_ord : ∀ i : Fin (m + 2), extractOrder (xs i) = ws i := by
      intro i
      dsimp only [xs]
      split_ifs with hzero hlast
      · have hi : i = 0 := Fin.ext hzero
        rw [hi, h0']
      · have hi : i = ⟨m + 1, Nat.lt_succ_self _⟩ := Fin.ext hlast
        rw [hi, hm']
      · exact (pick i).2.2
    refine ⟨xStar, m + 1, xs, hxStar, hopt, ?_, ?_, hxs_feas, fun i ↦ ?_⟩
    · simp [xs]
    · simp [xs]
    · rw [hxs_ord i.succ, hxs_ord i.castSucc]
      exact hstep' i

/-- **Theorem 2 (`\label{thm3}`, SGS-realized version under distinct same-pool start times)**:
when `sgsSchedule P w` assigns distinct start times within every pool for all `w ∈ B_f(P)`, the
intermediate and terminal schedules in the insertion path from `x` to an optimal schedule `xStar`
are given explicitly by `sgsSchedule P` along the order-space path. -/
theorem exists_optimal_sgs_insert_path_of_strict [Fintype V] [DecidableEq V] [DecidableEq C]
    [Finite C] [LinearOrder V] {P : Problem V C r} (hP : P.IsWellFormed)
    (hstrict : ∀ w : ScheduleOrder V C, IsFeasibleOrder P w →
      ∀ u v : V, u ≠ v → w.pool u = w.pool v →
        (sgsSchedule P w).start u ≠ (sgsSchedule P w).start v)
    {x : Schedule V C} (hx : IsFeasibleSchedule P x) :
    ∃ (xStar : Schedule V C) (m : ℕ) (ws : Fin (m + 1) → ScheduleOrder V C)
      (xs : Fin (m + 1) → Schedule V C),
      IsFeasibleSchedule P xStar ∧
      (∀ y : Schedule V C, IsFeasibleSchedule P y → makespan P xStar ≤ makespan P y) ∧
      xs 0 = x ∧ xs ⟨m, Nat.lt_succ_self m⟩ = xStar ∧
      (∀ i : Fin (m + 1), IsFeasibleOrder P (ws i)) ∧
      (∀ i : Fin (m + 1), i.1 ≠ 0 → xs i = sgsSchedule P (ws i)) ∧
      (∀ i : Fin (m + 1), IsFeasibleSchedule P (xs i)) ∧
      (∀ i : Fin m, ws i.succ ∈ insertNeighborhood P (ws i.castSucc)) ∧
      (∀ i : Fin m,
        extractOrder (xs i.succ) ∈ insertNeighborhood P (extractOrder (xs i.castSucc))) := by
  obtain ⟨xOpt, hxOpt, hopt0⟩ := exists_optimal_feasibleSchedule hP ⟨x, hx⟩
  have hoco := sgsSchedule_isStrictOCO_of_strict hP hstrict
  obtain ⟨xStar, hreach, hxStar, heqStar, hopt⟩ :=
    exists_reachable_optimal_in_fiber_of_isStrictOCO hP
      (by rintro _ ⟨w, hw, rfl⟩; exact isFeasibleSchedule_sgsSchedule hP hw) hoco hxOpt hopt0
  obtain ⟨wStar, hwStar, rfl⟩ := hreach
  by_cases hV : IsEmpty V
  · refine ⟨x, 0, fun _ ↦ extractOrder x, fun _ ↦ x, hx, ?_, rfl, rfl,
      fun _ ↦ isFeasibleOrder_extractOrder hP hx, fun i hi ↦ (hi (by simp)).elim,
      fun _ ↦ hx, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    intro y hy
    have heq : x = sgsSchedule P wStar := by ext v <;> exact isEmptyElim v
    rw [heq]; exact hopt y hy
  · have : Nonempty V := not_isEmpty_iff.mp hV
    have hw := isFeasibleOrder_extractOrder hP hx
    obtain ⟨m0, ws0, h0, hm0, hfeas0, hstep0⟩ :=
      feasibleOrders_connected_under_insert hP hw hwStar
    obtain ⟨m, ws, h0', hm', hfeas', hstep'⟩ := pad_insert_path h0 hm0 hfeas0 hstep0
    let xs : Fin (m + 2) → Schedule V C := fun i ↦
      if i.1 = 0 then x else sgsSchedule P (ws i)
    have hxs_ord : ∀ i : Fin (m + 2), extractOrder (xs i) = ws i := by
      intro i
      dsimp only [xs]
      split_ifs with hzero
      · have hi : i = 0 := Fin.ext hzero
        rw [hi, h0']
      · exact extractOrder_sgsSchedule_eq_of_strict (hfeas' i) (hstrict (ws i) (hfeas' i))
    refine ⟨sgsSchedule P wStar, m + 1, ws, xs, hxStar, hopt, ?_, ?_, hfeas', fun i hi ↦ ?_,
      fun i ↦ ?_, hstep', fun i ↦ ?_⟩
    · simp [xs]
    · simp [xs, hm']
    · dsimp only [xs]
      exact ite_eq_right_iff.mpr fun h ↦ (hi h).elim
    · dsimp only [xs]
      split_ifs with hzero
      · exact hx
      · exact isFeasibleSchedule_sgsSchedule hP (hfeas' i)
    · rw [hxs_ord i.succ, hxs_ord i.castSucc]
      exact hstep' i

/-- One-step SGS local search selection over `insertNeighborhood P (extractOrder x)`: whenever `V`
is nonempty and `x` is feasible, there exists a neighbor `w' ∈ N(T(x))` minimizing
`makespan P (sgsSchedule P ·)` over `N(T(x))`, and `sgsSchedule P w'` is feasible with makespan at
most `makespan P x`. -/
theorem exists_localSearchStep_min [Fintype V] [DecidableEq V] [DecidableEq C] [Finite C]
    [LinearOrder V] {P : Problem V C r} (hP : P.IsWellFormed) [Nonempty V]
    {x : Schedule V C} (hx : IsFeasibleSchedule P x) :
    ∃ w' ∈ insertNeighborhood P (extractOrder x),
      IsFeasibleSchedule P (sgsSchedule P w') ∧
      makespan P (sgsSchedule P w') ≤ makespan P x ∧
      ∀ z ∈ insertNeighborhood P (extractOrder x),
        makespan P (sgsSchedule P w') ≤ makespan P (sgsSchedule P z) := by
  classical
  let w := extractOrder x
  have hw : IsFeasibleOrder P w := isFeasibleOrder_extractOrder hP hx
  let instF : Fintype {z : ScheduleOrder V C // IsScheduleOrder P z} :=
    @Fintype.ofFinite _ (finite_subtype_isScheduleOrder P)
  let N : Finset {z : ScheduleOrder V C // IsScheduleOrder P z} :=
    (@Finset.univ _ instF).filter fun z ↦ z.1 ∈ insertNeighborhood P w
  have hw_in : (⟨w, hw.isScheduleOrder⟩ : {z : ScheduleOrder V C // IsScheduleOrder P z}) ∈ N :=
    Finset.mem_filter.mpr ⟨@Finset.mem_univ _ instF _, mem_insertNeighborhood_self hw⟩
  obtain ⟨zStar, hzStar_mem, hzStar_min⟩ :=
    Finset.exists_min_image N (fun z ↦ makespan P (sgsSchedule P z.1)) ⟨_, hw_in⟩
  have hzStar_in : zStar.1 ∈ insertNeighborhood P w := (Finset.mem_filter.mp hzStar_mem).2
  have hle_sgs : makespan P (sgsSchedule P zStar.1) ≤ makespan P (sgsSchedule P w) :=
    hzStar_min ⟨w, hw.isScheduleOrder⟩ hw_in
  have hle_x : makespan P (sgsSchedule P w) ≤ makespan P x :=
    (sgsSchedule_dominates_compatible hP hw hx (isOrderCompatible_extractOrder x)).2
  refine ⟨zStar.1, hzStar_in, isFeasibleSchedule_sgsSchedule hP hzStar_in.1, hle_sgs.trans hle_x,
    fun z hz ↦ ?_⟩
  exact hzStar_min ⟨z, hz.1.isScheduleOrder⟩
    (Finset.mem_filter.mpr ⟨@Finset.mem_univ _ instF _, hz⟩)

end ConnectivityAndTheorem2

end Papers.arxiv_2603_23249
