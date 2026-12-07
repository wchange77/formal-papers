module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos G. Evgenidis, Nikos A. Mitsiou,
   Sotiris A. Tegos, Panagiotis D. Diamantoulakis, George K. Karagiannidis, "Split Learning in
   Computer Vision for Semantic Segmentation Delay Minimization", arXiv:2412.14272 (v1),
   https://arxiv.org/abs/2412.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Papers.arxiv_2412_14272.SystemModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.OrderClosed

/-!
# Serial Queue Delay, Problem `(P3)`, and Queue Breaks (`arXiv:2412.14272`)

Formalization of the serial-processing queue model, simultaneous-arrival optimization problem
`(P3)`, and unbroken/broken sub-queue completion formulas from Sections IV-B, V, and Appendix A of
Evgenidis et al. (`arXiv:2412.14272v1`).

## Main declarations

- **Serial Queue & Sorting (`Eq. (10)`)**: `serialCompletion`, `queueDelay`, `IsArrivalSorted`,
  `exists_arrivalSortedPerm`, `deviceCompletion_le_queueDelay`.
- **Problem `(P3)`**: `simultaneousArrivalObj`,
  `matrixSimultaneousArrivalObj`, `IsP3Optimal`, `convexOn_simultaneousArrivalObj`,
  `exists_min_p3BandwidthSubproblem`, `exists_isP3Optimal`, `exists_isP3Optimal_matrix`,
  `p3Optimal_le_queueFirstLayer`, `p3_discrete_threshold_decomp`, and
  `erratum_p3_greedy_cut_suboptimal`.
- **Queue Breaks & Sub-Queues (`Def. 1`, `Eqs. (11)–(14)`)**: `IsQueueBreak`, `breakSet`,
  `IsUnbrokenQueue`, `isUnbrokenQueue_iff_max_eq_left`, `IsBrokenQueue`,
  `isBrokenQueue_two_min_eq_max`, `subqueue_serialCompletion_eq`,
  `serialCompletion_last_of_unbroken`, `serialCompletion_last_of_nonempty_breakSet`.
-/

public section

namespace Papers.arxiv_2412_14272

open Set Filter Topology Real

/-! ### Serial Queue Completion Recursion and Arrival Sorting (Eq. (10), Sec. IV-B) -/

section SerialQueue

private noncomputable def serialCompletionAux {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) : ℕ → ℝ
  | 0 => if h : 0 < K then C ⟨0, h⟩ + F ⟨0, h⟩ / fMax else 0
  | i + 1 => if h : i + 1 < K then
      max (serialCompletionAux C F fMax i) (C ⟨i + 1, h⟩) + F ⟨i + 1, h⟩ / fMax else 0

/-- Serial queue completion time $I_k$ of the $k$-th device in queue order (`Eq. (10)`). -/
noncomputable def serialCompletion {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) (k : Fin K) : ℝ :=
  serialCompletionAux C F fMax k.val

@[simp, grind =] lemma serialCompletion_zero {n : ℕ} (C F : Fin (n + 1) → ℝ) (fMax : ℝ) :
    serialCompletion C F fMax 0 = C 0 + F 0 / fMax := by
  simp [serialCompletion, serialCompletionAux]

@[simp, grind =] lemma serialCompletion_succ {n : ℕ} (C F : Fin (n + 1) → ℝ) (fMax : ℝ)
    (j : Fin n) : serialCompletion C F fMax j.succ =
      max (serialCompletion C F fMax j.castSucc) (C j.succ) + F j.succ / fMax := by
  simp [serialCompletion, serialCompletionAux, Fin.val_succ, Fin.val_castSucc]; rfl

lemma serialCompletion_of_val_eq_zero {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) {k : Fin K}
    (hk : k.val = 0) : serialCompletion C F fMax k = C k + F k / fMax := by
  rw [show k = ⟨0, k.pos⟩ from Fin.ext hk]; simp [serialCompletion, serialCompletionAux, k.pos]

lemma serialCompletion_of_val_pos {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) {k : Fin K}
    (hk : 0 < k.val) : serialCompletion C F fMax k =
      max (serialCompletion C F fMax ⟨k.val - 1, by omega⟩) (C k) + F k / fMax := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hlt : m + 1 < K := by omega
  have hk' : k = ⟨m + 1, hlt⟩ := Fin.ext (by omega)
  rw [show (⟨k.val - 1, by omega⟩ : Fin K) = ⟨m, Nat.lt_of_succ_lt hlt⟩ from
    Fin.ext (by simp [hm])]
  simp [serialCompletion, hm, serialCompletionAux, hlt, ← hk']

theorem add_workload_le_serialCompletion {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) (k : Fin K) :
    C k + F k / fMax ≤ serialCompletion C F fMax k := by
  rcases Nat.eq_zero_or_pos k.val with hk | hk
  · rw [serialCompletion_of_val_eq_zero C F fMax hk]
  · rw [serialCompletion_of_val_pos C F fMax hk]; exact add_le_add_left (le_max_right _ _) _

theorem le_serialCompletion_sub {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) (k : Fin K) :
    C k ≤ serialCompletion C F fMax k - F k / fMax := by
  linarith [add_workload_le_serialCompletion C F fMax k]

theorem prev_serialCompletion_le_sub {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) {k : Fin K}
    (hk : 0 < k.val) : serialCompletion C F fMax ⟨k.val - 1, by omega⟩ ≤
      serialCompletion C F fMax k - F k / fMax := by
  rw [serialCompletion_of_val_pos C F fMax hk]
  linarith [le_max_left (serialCompletion C F fMax ⟨k.val - 1, by omega⟩) (C k)]

/-- Serial completion times are monotone along queue positions when `0 < fMax` and `0 ≤ F`. -/
theorem serialCompletion_mono_idx {K : ℕ} (C F : Fin K → ℝ) {fMax : ℝ} (hf : 0 < fMax)
    (hF : ∀ i, 0 ≤ F i) {a b : Fin K} (hab : a ≤ b) :
    serialCompletion C F fMax a ≤ serialCompletion C F fMax b := by
  rcases K with _ | n
  · exact a.elim0
  · induction b using Fin.induction with
    | zero => rw [Fin.le_zero_iff.mp hab]
    | succ j ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · rw [serialCompletion_succ]
        exact (ih (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hlt)))).trans
          (le_add_of_le_of_nonneg (le_max_left _ _) (div_nonneg (hF j.succ) hf.le))

/-- Prefix agreement of `(C, F)` up to `b` implies equality of `serialCompletion` up to `b`. -/
theorem serialCompletion_eq_of_eq_le {K : ℕ} {C C' F F' : Fin K → ℝ} {fMax : ℝ} {b : Fin K}
    (hC : ∀ i ≤ b, C i = C' i) (hF : ∀ i ≤ b, F i = F' i) :
    ∀ k ≤ b, serialCompletion C F fMax k = serialCompletion C' F' fMax k := by
  intro k hkb; rcases K with _ | n
  · exact k.elim0
  · induction k using Fin.induction with
    | zero => rw [serialCompletion_zero, serialCompletion_zero, hC 0 hkb, hF 0 hkb]
    | succ j ih =>
      rw [serialCompletion_succ, serialCompletion_succ,
        ih (Fin.castSucc_lt_succ.le.trans hkb), hC j.succ hkb, hF j.succ hkb]

/-- Total serial queue inference delay $I_K$ under arrival permutation `σ` (`Eq. (10)`). -/
noncomputable def queueDelay {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L)
    (cut : Fin (n + 1) → Fin L) (B : Fin (n + 1) → ℝ) (fMax : ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) : ℝ :=
  serialCompletion (fun k ↦ localTxDelay (devices (σ k)) (cut (σ k)) (B (σ k)))
    (fun k ↦ serverWorkload (devices (σ k)) (cut (σ k))) fMax (Fin.last n)
lemma queueDelay_def {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L)
    (cut : Fin (n + 1) → Fin L) (B : Fin (n + 1) → ℝ) (fMax : ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) : queueDelay devices cut B fMax σ =
      serialCompletion (fun k ↦ localTxDelay (devices (σ k)) (cut (σ k)) (B (σ k)))
        (fun k ↦ serverWorkload (devices (σ k)) (cut (σ k))) fMax (Fin.last n) := by rfl
@[simp, grind =] lemma queueDelay_apply {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L)
    (cut : Fin (n + 1) → Fin L) (B : Fin (n + 1) → ℝ) (fMax : ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) : queueDelay devices cut B fMax σ =
      serialCompletion (fun k ↦ localTxDelay (devices (σ k)) (cut (σ k)) (B (σ k)))
        (fun k ↦ serverWorkload (devices (σ k)) (cut (σ k))) fMax (Fin.last n) := by rfl

/-- When `0 < fMax`, every position `i` in the queue completes no later than `queueDelay`. -/
theorem deviceCompletion_le_queueDelay {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L)
    (cut : Fin (n + 1) → Fin L) (B : Fin (n + 1) → ℝ) {fMax : ℝ} (hfMax : 0 < fMax)
    (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    serialCompletion (fun k ↦ localTxDelay (devices (σ k)) (cut (σ k)) (B (σ k)))
      (fun k ↦ serverWorkload (devices (σ k)) (cut (σ k))) fMax i ≤
      queueDelay devices cut B fMax σ := by
  rw [queueDelay_apply]
  exact serialCompletion_mono_idx _ _ hfMax
    (fun k ↦ serverWorkload_nonneg (devices (σ k)) (cut (σ k))) (Fin.le_last i)

/-- Permutation `σ` sorts devices in nondecreasing arrival delay (`Section IV-B`, `Algorithm 1`). -/
def IsArrivalSorted {K : ℕ} (C : Fin K → ℝ) (σ : Equiv.Perm (Fin K)) : Prop := Monotone (C ∘ σ)
lemma isArrivalSorted_def {K : ℕ} (C : Fin K → ℝ) (σ : Equiv.Perm (Fin K)) :
    IsArrivalSorted C σ = Monotone (C ∘ σ) := by rfl
@[simp, grind =] lemma isArrivalSorted_iff {K : ℕ} (C : Fin K → ℝ) (σ : Equiv.Perm (Fin K)) :
    IsArrivalSorted C σ ↔ Monotone (C ∘ σ) := by rfl

/-- Every arrival-delay vector `C : Fin K → ℝ` admits an arrival-sorted queue permutation `σ`. -/
theorem exists_arrivalSortedPerm {K : ℕ} (C : Fin K → ℝ) :
    ∃ σ : Equiv.Perm (Fin K), IsArrivalSorted C σ :=
  ⟨Tuple.sort C, by rw [isArrivalSorted_iff]; exact Tuple.monotone_sort C⟩

end SerialQueue

/-! ### Simultaneous-Arrival Minimax Problem `(P3)` (`\label{eq:minmaxDevice}`, Sec. IV-B1) -/

section ProblemP3

/-- Objective of the simultaneous-arrival minimax problem `(P3)`. -/
noncomputable def simultaneousArrivalObj {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L)
    (cut : Fin (n + 1) → Fin L) (B : Fin (n + 1) → ℝ) (fMax : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k ↦ localTxDelay (devices k) (cut k) (B k)) +
    (∑ k : Fin (n + 1), serverWorkload (devices k) (cut k)) / fMax
lemma simultaneousArrivalObj_def {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L)
    (cut : Fin (n + 1) → Fin L) (B : Fin (n + 1) → ℝ) (fMax : ℝ) :
    simultaneousArrivalObj devices cut B fMax =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ localTxDelay (devices k) (cut k) (B k)) +
        (∑ k : Fin (n + 1), serverWorkload (devices k) (cut k)) / fMax := by rfl
@[simp, grind =] lemma simultaneousArrivalObj_apply {n L : ℕ}
    (devices : Fin (n + 1) → EdgeDevice L) (cut : Fin (n + 1) → Fin L)
    (B : Fin (n + 1) → ℝ) (fMax : ℝ) : simultaneousArrivalObj devices cut B fMax =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ localTxDelay (devices k) (cut k) (B k)) +
        (∑ k : Fin (n + 1), serverWorkload (devices k) (cut k)) / fMax := by rfl

/-- Binary-matrix form of Problem `(P3)`. -/
noncomputable def matrixSimultaneousArrivalObj {n L : ℕ}
    (devices : Fin (n + 1) → EdgeDevice L) (a : Fin (n + 1) → Fin L → ℝ)
    (B : Fin (n + 1) → ℝ) (fMax : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
      (fun k ↦ ∑ l : Fin L, a k l * localTxDelay (devices k) l (B k)) +
    ∑ k : Fin (n + 1), (∑ l : Fin L, a k l * serverWorkload (devices k) l) / fMax
lemma matrixSimultaneousArrivalObj_def {n L : ℕ}
    (devices : Fin (n + 1) → EdgeDevice L) (a : Fin (n + 1) → Fin L → ℝ)
    (B : Fin (n + 1) → ℝ) (fMax : ℝ) : matrixSimultaneousArrivalObj devices a B fMax =
      Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ ∑ l : Fin L, a k l * localTxDelay (devices k) l (B k)) +
        ∑ k : Fin (n + 1), (∑ l : Fin L, a k l * serverWorkload (devices k) l) / fMax := by rfl

@[simp, grind =] lemma matrixSimultaneousArrivalObj_oneHotSlicing {n L : ℕ}
    (devices : Fin (n + 1) → EdgeDevice L) (cut : Fin (n + 1) → Fin L)
    (B : Fin (n + 1) → ℝ) (fMax : ℝ) :
    matrixSimultaneousArrivalObj devices (oneHotSlicing cut) B fMax =
      simultaneousArrivalObj devices cut B fMax := by
  simp only [matrixSimultaneousArrivalObj_def, simultaneousArrivalObj_apply,
    sum_oneHotSlicing_mul, div_eq_mul_inv, ← Finset.sum_mul]

/-- Global optimality predicate for Problem `(P3)`. -/
def IsP3Optimal {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L) (bTot fMax : ℝ)
    (cut : Fin (n + 1) → Fin L) (B : Fin (n + 1) → ℝ) : Prop :=
  IsBandwidthFeasible bTot B ∧ ∀ (cut' : Fin (n + 1) → Fin L) (B' : Fin (n + 1) → ℝ),
    IsBandwidthFeasible bTot B' →
      simultaneousArrivalObj devices cut B fMax ≤ simultaneousArrivalObj devices cut' B' fMax
lemma isP3Optimal_def {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L) (bTot fMax : ℝ)
    (cut : Fin (n + 1) → Fin L) (B : Fin (n + 1) → ℝ) : IsP3Optimal devices bTot fMax cut B =
      (IsBandwidthFeasible bTot B ∧ ∀ (cut' : Fin (n + 1) → Fin L) (B' : Fin (n + 1) → ℝ),
        IsBandwidthFeasible bTot B' →
          simultaneousArrivalObj devices cut B fMax ≤
            simultaneousArrivalObj devices cut' B' fMax) := by rfl
@[simp, grind =] lemma isP3Optimal_iff {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L)
    (bTot fMax : ℝ) (cut : Fin (n + 1) → Fin L) (B : Fin (n + 1) → ℝ) :
    IsP3Optimal devices bTot fMax cut B ↔ IsBandwidthFeasible bTot B ∧
      ∀ (cut' : Fin (n + 1) → Fin L) (B' : Fin (n + 1) → ℝ), IsBandwidthFeasible bTot B' →
        simultaneousArrivalObj devices cut B fMax ≤
          simultaneousArrivalObj devices cut' B' fMax := by rfl

/-- Problem `(P3)` objective is convex in `B` over `{B | ∀ k, 0 < B k}` for fixed `cut`. -/
theorem convexOn_simultaneousArrivalObj {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L)
    (cut : Fin (n + 1) → Fin L) (fMax : ℝ) :
    ConvexOn ℝ {B : Fin (n + 1) → ℝ | ∀ k, 0 < B k}
      (fun B ↦ simultaneousArrivalObj devices cut B fMax) := by
  refine ⟨fun x hx y hy a b ha hb hab k ↦ ?_, fun B₁ hB₁ B₂ hB₂ a b ha hb hab ↦ ?_⟩
  · rcases ha.eq_or_lt with rfl | ha'
    · simp at hab; simpa [hab] using hy k
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx k)) (mul_nonneg hb (hy k).le)
  · simp only [simultaneousArrivalObj_apply, smul_eq_mul]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun k ↦ localTxDelay (devices k) (cut k) ((a • B₁ + b • B₂) k)) ≤
        a * Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ localTxDelay (devices k) (cut k) (B₁ k)) +
        b * Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ localTxDelay (devices k) (cut k) (B₂ k)) :=
      Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ by
        have hk := (convexOn_localTxDelay (devices k) (cut k)).2 (hB₁ k) (hB₂ k) ha hb hab
        simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at hk ⊢
        exact hk.trans (add_le_add
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ localTxDelay (devices j) (cut j)
            (B₁ j)) (Finset.mem_univ k)) ha)
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ localTxDelay (devices j) (cut j)
            (B₂ j)) (Finset.mem_univ k)) hb))
    have hconst : a * ((∑ k : Fin (n + 1), serverWorkload (devices k) (cut k)) / fMax) +
        b * ((∑ k : Fin (n + 1), serverWorkload (devices k) (cut k)) / fMax) =
        (∑ k : Fin (n + 1), serverWorkload (devices k) (cut k)) / fMax := by
      rw [← add_mul, hab, one_mul]
    linarith

private lemma fin_Iic_succ {n : ℕ} (k : Fin n) :
    Finset.Iic k.succ = insert k.succ (Finset.Iic k.castSucc) := by
  ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.val_succ,
    Fin.val_castSucc, Fin.ext_iff]; omega

/-- Total serial completion delay is bounded above by `sup_k C_k + (∑ k, F_k) / fMax`. -/
theorem serialCompletion_last_le_sup_add_sum {n : ℕ} (C F : Fin (n + 1) → ℝ) {fMax : ℝ}
    (hf : 0 ≤ fMax) (hF : ∀ k, 0 ≤ F k) :
    serialCompletion C F fMax (Fin.last n) ≤
      Finset.univ.sup' Finset.univ_nonempty C + (∑ k : Fin (n + 1), F k) / fMax := by
  have hpref : ∀ i : Fin (n + 1), serialCompletion C F fMax i ≤
      Finset.univ.sup' Finset.univ_nonempty C + (∑ j ∈ Finset.Iic i, F j) / fMax := fun i ↦ by
    induction i using Fin.induction with
    | zero =>
      rw [serialCompletion_zero, show Finset.Iic (0 : Fin (n + 1)) = {0} by ext j; simp,
        Finset.sum_singleton]
      exact add_le_add_left (Finset.le_sup' C (Finset.mem_univ (0 : Fin (n + 1)))) _
    | succ k ih =>
      rw [serialCompletion_succ, fin_Iic_succ, Finset.sum_insert
        (by simp [Finset.mem_Iic, not_le.mpr Fin.castSucc_lt_succ]),
        add_comm (F k.succ), add_div, ← add_assoc]
      exact add_le_add_left (max_le ih (le_add_of_le_of_nonneg
        (Finset.le_sup' C (Finset.mem_univ k.succ))
        (div_nonneg (Finset.sum_nonneg fun j _ ↦ hF j) hf))) _
  simpa [show Finset.Iic (Fin.last n) = Finset.univ by ext j; simp [Fin.le_last]] using
    hpref (Fin.last n)

/-- For any arrival ordering `σ`, `queueDelay` never exceeds `simultaneousArrivalObj` `(P3)`. -/
theorem queueDelay_le_simultaneousArrivalObj {n L : ℕ}
    (devices : Fin (n + 1) → EdgeDevice L) (cut : Fin (n + 1) → Fin L)
    (B : Fin (n + 1) → ℝ) {fMax : ℝ} (hf : 0 ≤ fMax) (σ : Equiv.Perm (Fin (n + 1))) :
    queueDelay devices cut B fMax σ ≤ simultaneousArrivalObj devices cut B fMax := by
  rw [queueDelay_apply, simultaneousArrivalObj_apply]
  have hle := serialCompletion_last_le_sup_add_sum
    (fun k ↦ localTxDelay (devices (σ k)) (cut (σ k)) (B (σ k)))
    (fun k ↦ serverWorkload (devices (σ k)) (cut (σ k))) hf
    (fun k ↦ serverWorkload_nonneg (devices (σ k)) (cut (σ k)))
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun k ↦ localTxDelay (devices (σ k)) (cut (σ k)) (B (σ k))) =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ localTxDelay (devices k) (cut k) (B k)) :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦
      Finset.le_sup' (fun j ↦ localTxDelay (devices j) (cut j) (B j)) (Finset.mem_univ (σ k)))
      (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ by
        simpa only [Equiv.apply_symm_apply] using Finset.le_sup'
          (fun j ↦ localTxDelay (devices (σ j)) (cut (σ j)) (B (σ j)))
          (Finset.mem_univ (σ.symm k)))
  rwa [hsup, Equiv.sum_comp σ (fun k ↦ serverWorkload (devices k) (cut k))] at hle

/-- If all arrival times equal `c₀`, `serialCompletion` attains `c₀ + ∑ F / fMax` exactly. -/
theorem serialCompletion_last_eq_of_const {n : ℕ} (C F : Fin (n + 1) → ℝ) {fMax c₀ : ℝ}
    (hf : 0 ≤ fMax) (hF : ∀ k, 0 ≤ F k) (hC : ∀ k, C k = c₀) :
    serialCompletion C F fMax (Fin.last n) = c₀ + (∑ k : Fin (n + 1), F k) / fMax := by
  have hpref : ∀ i : Fin (n + 1),
      serialCompletion C F fMax i = c₀ + (∑ j ∈ Finset.Iic i, F j) / fMax := fun i ↦ by
    induction i using Fin.induction with
    | zero =>
      rw [serialCompletion_zero, hC 0, show Finset.Iic (0 : Fin (n + 1)) = {0} by ext j; simp,
        Finset.sum_singleton]
    | succ k ih =>
      rw [serialCompletion_succ, ih, hC k.succ,
        max_eq_left (le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun j _ ↦ hF j) hf)),
        fin_Iic_succ, Finset.sum_insert
        (by simp [Finset.mem_Iic, not_le.mpr Fin.castSucc_lt_succ]),
        add_comm (F k.succ), add_div, add_assoc]
  simpa [show Finset.Iic (Fin.last n) = Finset.univ by ext j; simp [Fin.le_last]] using
    hpref (Fin.last n)

/-- Under simultaneous arrival (`∀ k, localTxDelay ... = c₀`), `queueDelay` equals `(P3)`. -/
theorem queueDelay_eq_simultaneousArrivalObj_of_const {n L : ℕ}
    (devices : Fin (n + 1) → EdgeDevice L) (cut : Fin (n + 1) → Fin L)
    (B : Fin (n + 1) → ℝ) {fMax c₀ : ℝ} (hf : 0 ≤ fMax)
    (hC : ∀ k, localTxDelay (devices k) (cut k) (B k) = c₀) (σ : Equiv.Perm (Fin (n + 1))) :
    queueDelay devices cut B fMax σ = simultaneousArrivalObj devices cut B fMax := by
  rw [queueDelay_apply, simultaneousArrivalObj_apply,
    serialCompletion_last_eq_of_const _ _ hf
      (fun k ↦ serverWorkload_nonneg (devices (σ k)) (cut (σ k))) (fun k ↦ hC (σ k))]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun k ↦ localTxDelay (devices k) (cut k) (B k)) = c₀ :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ (hC k).le)
      (hC 0 ▸ Finset.le_sup' (fun k ↦ localTxDelay (devices k) (cut k) (B k)) (Finset.mem_univ 0))
  rw [hsup, Equiv.sum_comp σ (fun k ↦ serverWorkload (devices k) (cut k))]

private lemma isCompact_bandwidthTruncSimplex (n : ℕ) (δ bTot : ℝ) (hδ : 0 < δ) :
    IsCompact {B : Fin (n + 1) → ℝ | (∀ k, δ ≤ B k) ∧ ∑ k, B k = bTot} := by
  refine (isCompact_univ_pi fun _ : Fin (n + 1) ↦
    isCompact_Icc (a := δ) (b := bTot)).of_isClosed_subset ?_ fun B ⟨hB1, hB2⟩ k _ ↦ ⟨hB1 k, by
      have hle := Finset.single_le_sum (fun j _ ↦ hδ.le.trans (hB1 j)) (Finset.mem_univ k)
      linarith⟩
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- Exact attainment for the fixed-slicing convex bandwidth subproblem of `(P3)`. -/
theorem exists_min_p3BandwidthSubproblem {n L : ℕ}
    (devices : Fin (n + 1) → EdgeDevice L) (cut : Fin (n + 1) → Fin L)
    {bTot fMax : ℝ} (hbTot : 0 < bTot) (hfMax : 0 < fMax)
    (hD : ∀ k, 0 < (devices k).txDataBits (cut k)) :
    ∃ Bstar : Fin (n + 1) → ℝ, IsBandwidthFeasible bTot Bstar ∧
      (∀ σ : Equiv.Perm (Fin (n + 1)),
        queueDelay devices cut Bstar fMax σ ≤ simultaneousArrivalObj devices cut Bstar fMax) ∧
      ∀ B : Fin (n + 1) → ℝ, IsBandwidthFeasible bTot B →
        simultaneousArrivalObj devices cut Bstar fMax ≤
          simultaneousArrivalObj devices cut B fMax := by
  have hK : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  let B0 : Fin (n + 1) → ℝ := fun _ ↦ bTot / (n + 1 : ℝ)
  have hB0_pos : ∀ k, 0 < B0 k := fun _ ↦ div_pos hbTot hK
  have hB0_sum : ∑ k : Fin (n + 1), B0 k = bTot := by
    simp only [B0, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; exact mul_div_cancel₀ bTot hK.ne'
  let Cmax0 : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun k ↦ localTxDelay (devices k) (cut k) (B0 k)
  have hex_δ : ∀ k : Fin (n + 1), ∃ δ > 0, δ ≤ B0 k ∧
      ∀ b, 0 < b → b < δ → Cmax0 < localTxDelay (devices k) (cut k) b := fun k ↦ by
    obtain ⟨u, hu, huSub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((tendsto_localTxDelay_nhdsGT_zero (devices k) (cut k) (hD k)).eventually
        (eventually_gt_atTop Cmax0))
    exact ⟨min (B0 k) u, lt_min (hB0_pos k) hu, min_le_left _ _,
      fun b hbpos hblt ↦ huSub ⟨hbpos, hblt.trans_le (min_le_right _ _)⟩⟩
  choose δk hδk using hex_δ
  let δB : ℝ := Finset.univ.inf' Finset.univ_nonempty δk
  have hδB_pos : 0 < δB := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ (hδk k).1
  have hB0_mem : B0 ∈ {B : Fin (n + 1) → ℝ | (∀ k, δB ≤ B k) ∧ ∑ k, B k = bTot} :=
    ⟨fun k ↦ (Finset.inf'_le _ (Finset.mem_univ k)).trans (hδk k).2.1, hB0_sum⟩
  have hcont : ContinuousOn (fun B ↦ simultaneousArrivalObj devices cut B fMax)
      {B : Fin (n + 1) → ℝ | (∀ k, δB ≤ B k) ∧ ∑ k, B k = bTot} := by
    simp only [simultaneousArrivalObj_apply]
    refine (ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun k _ ↦ ?_).add continuousOn_const
    exact (continuousOn_localTxDelay (devices k) (cut k)).comp (continuous_apply k).continuousOn
      fun B hB ↦ hδB_pos.trans_le (hB.1 k)
  have himg := (isCompact_bandwidthTruncSimplex n δB bTot hδB_pos).image_of_continuousOn hcont
  obtain ⟨Bstar, hBs_mem, hBs_min⟩ := himg.sInf_mem ⟨_, B0, hB0_mem, rfl⟩
  have hBs_le : ∀ B, (∀ k, δB ≤ B k) → ∑ k, B k = bTot →
      simultaneousArrivalObj devices cut Bstar fMax ≤ simultaneousArrivalObj devices cut B fMax :=
    fun B h1 h2 ↦ hBs_min.le.trans (csInf_le himg.bddBelow ⟨B, ⟨h1, h2⟩, rfl⟩)
  refine ⟨Bstar, (isBandwidthFeasible_iff bTot Bstar).mpr
    ⟨fun k ↦ hδB_pos.trans_le (hBs_mem.1 k), hBs_mem.2⟩,
    fun σ ↦ queueDelay_le_simultaneousArrivalObj _ _ _ hfMax.le σ, fun B hB ↦ ?_⟩
  rcases (isBandwidthFeasible_iff bTot B).mp hB with ⟨hB_pos, hB_sum⟩
  by_cases hAll : ∀ k, δB ≤ B k
  · exact hBs_le B hAll hB_sum
  · push Not at hAll; obtain ⟨k, hBk⟩ := hAll
    have hsup_gt : Cmax0 < Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ localTxDelay (devices j) (cut j) (B j)) :=
      ((hδk k).2.2 (B k) (hB_pos k) (hBk.trans_le
        (Finset.inf'_le _ (Finset.mem_univ k)))).trans_le
        (Finset.le_sup' (fun j ↦ localTxDelay (devices j) (cut j) (B j)) (Finset.mem_univ k))
    exact (hBs_le B0 hB0_mem.1 hB0_mem.2).trans (by
      rw [simultaneousArrivalObj_apply, simultaneousArrivalObj_apply]
      exact (add_lt_add_left hsup_gt _).le)

/-- Existence of a globally optimal joint policy `(cutStar, Bstar)` for Problem `(P3)`. -/
theorem exists_isP3Optimal {n L : ℕ} [NeZero L]
    (devices : Fin (n + 1) → EdgeDevice L) {bTot fMax : ℝ}
    (hbTot : 0 < bTot) (hfMax : 0 < fMax) (hD : ∀ k l, 0 < (devices k).txDataBits l) :
    ∃ (cutStar : Fin (n + 1) → Fin L) (Bstar : Fin (n + 1) → ℝ),
      IsP3Optimal devices bTot fMax cutStar Bstar ∧ ∀ σ : Equiv.Perm (Fin (n + 1)),
        queueDelay devices cutStar Bstar fMax σ ≤
          simultaneousArrivalObj devices cutStar Bstar fMax := by
  have hex : ∀ cut : Fin (n + 1) → Fin L, ∃ Bstar : Fin (n + 1) → ℝ,
      IsBandwidthFeasible bTot Bstar ∧ ∀ B : Fin (n + 1) → ℝ, IsBandwidthFeasible bTot B →
        simultaneousArrivalObj devices cut Bstar fMax ≤
          simultaneousArrivalObj devices cut B fMax := fun cut ↦ by
    obtain ⟨Bstar, hfeas, _, hmin⟩ :=
      exists_min_p3BandwidthSubproblem devices cut hbTot hfMax (fun k ↦ hD k (cut k))
    exact ⟨Bstar, hfeas, hmin⟩
  choose Bopt hBopt using hex
  obtain ⟨cutStar, _, hcutStar⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun cut : Fin (n + 1) → Fin L ↦ simultaneousArrivalObj devices cut (Bopt cut) fMax)
  refine ⟨cutStar, Bopt cutStar, ⟨(hBopt cutStar).1, fun cut' B' hB' ↦ ?_⟩,
    fun σ ↦ queueDelay_le_simultaneousArrivalObj _ _ _ hfMax.le σ⟩
  exact (hcutStar.symm ▸ Finset.inf'_le
    (fun cut ↦ simultaneousArrivalObj devices cut (Bopt cut) fMax)
    (Finset.mem_univ cut')).trans ((hBopt cut').2 B' hB')

/-- Binary-matrix global optimality attainment for Problem `(P3)`. -/
theorem exists_isP3Optimal_matrix {n L : ℕ} [NeZero L]
    (devices : Fin (n + 1) → EdgeDevice L) {bTot fMax : ℝ}
    (hbTot : 0 < bTot) (hfMax : 0 < fMax) (hD : ∀ k l, 0 < (devices k).txDataBits l) :
    ∃ (aStar : Fin (n + 1) → Fin L → ℝ) (Bstar : Fin (n + 1) → ℝ),
      IsSlicingFeasible aStar ∧ IsBandwidthFeasible bTot Bstar ∧
      ∀ a B, IsSlicingFeasible a → IsBandwidthFeasible bTot B →
        matrixSimultaneousArrivalObj devices aStar Bstar fMax ≤
          matrixSimultaneousArrivalObj devices a B fMax := by
  obtain ⟨cutStar, Bstar, hopt, _⟩ := exists_isP3Optimal devices hbTot hfMax hD
  rcases (isP3Optimal_iff devices bTot fMax cutStar Bstar).mp hopt with ⟨hBs, hmin⟩
  refine ⟨oneHotSlicing cutStar, Bstar, isSlicingFeasible_oneHotSlicing cutStar, hBs,
    fun a B ha hB ↦ ?_⟩
  obtain ⟨cut, rfl⟩ := (isSlicingFeasible_iff_exists_oneHotSlicing a).mp ha
  simpa using hmin cut B hB

/-- `"Queue first layer"` baseline comparison (`Section V`, `Table III`). -/
theorem p3Optimal_le_queueFirstLayer {n L : ℕ} [NeZero L]
    {devices : Fin (n + 1) → EdgeDevice L} {bTot fMax : ℝ}
    {cutStar : Fin (n + 1) → Fin L} {Bstar B₀ : Fin (n + 1) → ℝ}
    (hOpt : IsP3Optimal devices bTot fMax cutStar Bstar) (hB₀ : IsBandwidthFeasible bTot B₀) :
    simultaneousArrivalObj devices cutStar Bstar fMax ≤
      simultaneousArrivalObj devices (fun _ ↦ 0) B₀ fMax :=
  hOpt.2 (fun _ ↦ 0) B₀ hB₀

/-- Candidate `(device, layer)` threshold pairs `(k₀, l₀)` feasible for all devices at `B`. -/
noncomputable def feasibleThresholdPairs {n L : ℕ}
    (devices : Fin (n + 1) → EdgeDevice L) (B : Fin (n + 1) → ℝ) :
    Finset (Fin (n + 1) × Fin L) := by
  classical
  exact Finset.univ.filter fun p ↦ ∀ k : Fin (n + 1), ∃ l : Fin L,
    localTxDelay (devices k) l (B k) ≤ localTxDelay (devices p.1) p.2 (B p.1)

@[simp, grind =] lemma mem_feasibleThresholdPairs {n L : ℕ}
    (devices : Fin (n + 1) → EdgeDevice L) (B : Fin (n + 1) → ℝ) (p : Fin (n + 1) × Fin L) :
    p ∈ feasibleThresholdPairs devices B ↔ ∀ k : Fin (n + 1), ∃ l : Fin L,
      localTxDelay (devices k) l (B k) ≤ localTxDelay (devices p.1) p.2 (B p.1) := by
  classical simp [feasibleThresholdPairs]

/-- Minimum server workload achievable by `dev` at bandwidth `b` subject to `localTxDelay ≤ τ`. -/
noncomputable def minServerWorkloadLe {L : ℕ} (dev : EdgeDevice L) (b τ : ℝ)
    (h : ∃ l : Fin L, localTxDelay dev l b ≤ τ) : ℝ := by
  classical
  exact (Finset.univ.filter fun l : Fin L ↦ localTxDelay dev l b ≤ τ).inf'
    (let ⟨l, hl⟩ := h; ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩)
    (fun l ↦ serverWorkload dev l)

private lemma minServerWorkloadLe_le {L : ℕ} (dev : EdgeDevice L) (b τ : ℝ)
    (h : ∃ l : Fin L, localTxDelay dev l b ≤ τ) {l : Fin L} (hl : localTxDelay dev l b ≤ τ) :
    minServerWorkloadLe dev b τ h ≤ serverWorkload dev l := by
  classical
  exact Finset.inf'_le (fun j ↦ serverWorkload dev j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)

private lemma exists_eq_minServerWorkloadLe {L : ℕ} (dev : EdgeDevice L) (b τ : ℝ)
    (h : ∃ l : Fin L, localTxDelay dev l b ≤ τ) :
    ∃ l : Fin L, localTxDelay dev l b ≤ τ ∧
      serverWorkload dev l = minServerWorkloadLe dev b τ h := by
  classical
  obtain ⟨l, hl, heq⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.univ.filter fun l : Fin L ↦ localTxDelay dev l b ≤ τ)
    (let ⟨l₀, hl₀⟩ := h; ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hl₀⟩⟩)
    (fun j ↦ serverWorkload dev j)
  exact ⟨l, (Finset.mem_filter.mp hl).2, heq.symm⟩

/-- Per-threshold device decoupling for `(P3)`'s discrete slicing subproblem at fixed `B`. -/
theorem p3_discrete_threshold_decomp {n L : ℕ} [NeZero L]
    (devices : Fin (n + 1) → EdgeDevice L) (B : Fin (n + 1) → ℝ)
    {fMax : ℝ} (hfMax : 0 < fMax) :
    ∃ hfeas : (feasibleThresholdPairs devices B).Nonempty,
      (feasibleThresholdPairs devices B).card ≤ (n + 1) * L ∧
      Finset.univ.inf' Finset.univ_nonempty
          (fun cut : Fin (n + 1) → Fin L ↦ simultaneousArrivalObj devices cut B fMax) =
        (feasibleThresholdPairs devices B).attach.inf' hfeas.attach fun ⟨p, hp⟩ ↦
          let τ := localTxDelay (devices p.1) p.2 (B p.1)
          τ + (∑ k : Fin (n + 1),
            minServerWorkloadLe (devices k) (B k) τ
              ((mem_feasibleThresholdPairs devices B p).mp hp k)) / fMax := by
  let cut0 : Fin (n + 1) → Fin L := fun _ ↦ 0
  obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k ↦ localTxDelay (devices k) (cut0 k) (B k))
  have hfeas : (feasibleThresholdPairs devices B).Nonempty :=
    ⟨(k0, cut0 k0), (mem_feasibleThresholdPairs devices B _).mpr fun k ↦
      ⟨cut0 k, hk0 ▸ Finset.le_sup' (fun j ↦ localTxDelay (devices j) (cut0 j) (B j))
        (Finset.mem_univ k)⟩⟩
  refine ⟨hfeas, (Finset.card_le_univ _).trans (by simp), le_antisymm ?_ ?_⟩
  · refine Finset.le_inf' hfeas.attach _ fun ⟨p, hp⟩ _ ↦ ?_
    let τ := localTxDelay (devices p.1) p.2 (B p.1)
    choose cutP hcutP using fun k ↦ exists_eq_minServerWorkloadLe (devices k) (B k) τ
      ((mem_feasibleThresholdPairs devices B p).mp hp k)
    refine (Finset.inf'_le _ (Finset.mem_univ cutP)).trans ?_
    rw [simultaneousArrivalObj_apply, Finset.sum_congr rfl fun k _ ↦ (hcutP k).2]
    exact add_le_add_left (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ (hcutP k).1) _
  · refine Finset.le_inf' Finset.univ_nonempty _ fun cut _ ↦ ?_
    obtain ⟨km, _, hkm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k ↦ localTxDelay (devices k) (cut k) (B k))
    have hle_km : ∀ k, localTxDelay (devices k) (cut k) (B k) ≤
        localTxDelay (devices km) (cut km) (B km) := fun k ↦
      hkm ▸ Finset.le_sup' (fun j ↦ localTxDelay (devices j) (cut j) (B j)) (Finset.mem_univ k)
    have hpm : (km, cut km) ∈ feasibleThresholdPairs devices B :=
      (mem_feasibleThresholdPairs devices B _).mpr fun k ↦ ⟨cut k, hle_km k⟩
    refine (Finset.inf'_le _ (Finset.mem_attach _ ⟨(km, cut km), hpm⟩)).trans ?_
    dsimp only; rw [simultaneousArrivalObj_apply]
    exact add_le_add hkm.symm.le (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun k _ ↦ minServerWorkloadLe_le (devices k) (B k) _ _ (hle_km k))
      hfMax.le)

/-- **Greedy-Slicing Suboptimality Counterexample for `(P3)` (`Section IV-B1`, line 368)**: on
`sampleENetDevice` (`Table IV` 3-BM encoder-regular-decoder `EdgeDevice 3`) at `B = fun _ ↦ 20e6`
and `fMax = 1e9`, `cutGreedy = fun _ ↦ 1` uniquely minimizes `localTxDelay sampleENetDevice l 20e6`
over `l : Fin 3`, yet slicing at `l = 2` (`serverWorkload = 0`) achieves strictly smaller `(P3)`
objective than `cutGreedy`. -/
theorem erratum_p3_greedy_cut_suboptimal :
    let dev : EdgeDevice 3 := sampleENetDevice
    let devices : Fin 1 → EdgeDevice 3 := fun _ ↦ dev
    let B : Fin 1 → ℝ := fun _ ↦ 20e6
    let fMax : ℝ := 1e9
    let cutGreedy : Fin 1 → Fin 3 := fun _ ↦ 1
    dev.arch.hasBalancedSampling ∧
      (∀ l : Fin 3, (dev.arch.modules l).workload = ((dev.arch.modules l).branchFlops : ℝ)) ∧
      (∀ l : Fin 3, l ≠ 1 → localTxDelay dev 1 20e6 < localTxDelay dev l 20e6) ∧
      simultaneousArrivalObj devices (fun _ ↦ 2) B fMax <
        simultaneousArrivalObj devices cutGreedy B fMax := by
  intro dev devices B fMax cutGreedy
  obtain ⟨hR_gt, hR_lt⟩ := sampleENetDevice_rate_bounds
  have hR_pos : 0 < dev.wireless.rate 20e6 := by dsimp [dev]; linarith
  have hfreq : dev.deviceFreq = 30e9 := sampleENetDevice_deviceFreq
  refine ⟨sampleENetDevice_balanced_and_positive.1, sampleENetDevice_balanced_and_positive.2.1,
    fun l hl ↦ ?_, ?_⟩
  · fin_cases l
    · change localTxDelay dev 1 20e6 < localTxDelay dev 0 20e6
      rw [localTxDelay_apply, localTxDelay_apply, sampleENetDevice_txDataBits_eq 0,
        sampleENetDevice_txDataBits_eq 1, sampleENetDevice_cumWorkload_eq 0,
        sampleENetDevice_cumWorkload_eq 1, hfreq]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have hdiff : (48e6 : ℝ) / 80e6 < (48e6 : ℝ) / dev.wireless.rate 20e6 :=
        div_lt_div_of_pos_left (by norm_num) hR_pos hR_lt
      have hsub : (96e6 + 2 * 512 * 1024 : ℝ) / dev.wireless.rate 20e6 -
          (48e6 + 2 * 512 * 1024 : ℝ) / dev.wireless.rate 20e6 =
          (48e6 : ℝ) / dev.wireless.rate 20e6 := by ring
      linarith
    · exact absurd rfl hl
    · change localTxDelay dev 1 20e6 < localTxDelay dev 2 20e6
      rw [localTxDelay_apply, localTxDelay_apply, sampleENetDevice_txDataBits_eq 1,
        sampleENetDevice_txDataBits_eq 2, sampleENetDevice_cumWorkload_eq 1,
        sampleENetDevice_cumWorkload_eq 2, hfreq]
      exact add_lt_add (div_lt_div_of_pos_right (by norm_num) hR_pos) (by norm_num)
  · have hW1 : dev.arch.cumWorkload 1 = 206045184 + 872415232 := by
      simpa using sampleENetDevice_cumWorkload_eq 1
    have hW2 : dev.arch.cumWorkload 2 = 206045184 + 872415232 + 5368709120 := by
      simpa using sampleENetDevice_cumWorkload_eq 2
    have hD1 : dev.txDataBits 1 = 48e6 + 2 * 512 * 1024 := by
      simpa using sampleENetDevice_txDataBits_eq 1
    have hD2 : dev.txDataBits 2 = 8 * 20 * 1024 * 2048 := by
      simpa using sampleENetDevice_txDataBits_eq 2
    have hrem2_0 : dev.arch.remWorkload 2 = 0 := SegArchitecture.remWorkload_last 2 dev.arch
    have hrem1 : serverWorkload dev 1 = 5368709120 := by
      rw [serverWorkload_apply]
      linarith [dev.arch.cumWorkload_add_remWorkload 1, dev.arch.cumWorkload_add_remWorkload 2]
    have hrem2 : serverWorkload dev 2 = 0 := by rw [serverWorkload_apply]; exact hrem2_0
    dsimp only [devices, B, cutGreedy, fMax]
    rw [simultaneousArrivalObj_apply, simultaneousArrivalObj_apply, Finset.sup'_const,
      Finset.sup'_const, Fin.sum_univ_one, Fin.sum_univ_one, hrem1, hrem2,
      localTxDelay_apply, localTxDelay_apply, hD1, hD2, hW1, hW2, hfreq]
    have htx2 : (8 * 20 * 1024 * 2048 : ℝ) / dev.wireless.rate 20e6 <
        (8 * 20 * 1024 * 2048 : ℝ) / 60e6 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hR_gt
    have htx1 : (48e6 + 2 * 512 * 1024 : ℝ) / 80e6 <
        (48e6 + 2 * 512 * 1024 : ℝ) / dev.wireless.rate 20e6 :=
      div_lt_div_of_pos_left (by norm_num) hR_pos hR_lt
    linarith

end ProblemP3

/-! ### Queue Breaks, Delay Identities, and Bandwidth Reallocation (Def. 1, Eqs. (11)–(15)) -/

section BreaksAndReallocation

/-- A queue break occurs at position `k` (`k.val > 0`) when `I_{k-1} < C_k` (`Def. 1`). -/
def IsQueueBreak {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) (k : Fin K) : Prop :=
  ∃ hk : 0 < k.val, serialCompletion C F fMax ⟨k.val - 1, by omega⟩ < C k
lemma isQueueBreak_def {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) (k : Fin K) :
    IsQueueBreak C F fMax k =
      (∃ hk : 0 < k.val, serialCompletion C F fMax ⟨k.val - 1, by omega⟩ < C k) := by rfl

@[simp] lemma isQueueBreak_zero {n : ℕ} (C F : Fin (n + 1) → ℝ) (fMax : ℝ) :
    ¬ IsQueueBreak C F fMax 0 := by rw [isQueueBreak_def]; rintro ⟨h, _⟩; exact Nat.not_lt_zero _ h

@[simp, grind =] lemma isQueueBreak_succ_iff {n : ℕ} (C F : Fin (n + 1) → ℝ) (fMax : ℝ)
    (j : Fin n) :
    IsQueueBreak C F fMax j.succ ↔ serialCompletion C F fMax j.castSucc < C j.succ := by
  rw [isQueueBreak_def]
  have hp : (⟨j.succ.val - 1, by omega⟩ : Fin (n + 1)) = j.castSucc :=
    Fin.ext (by simp [Fin.val_succ, Fin.val_castSucc])
  exact ⟨fun ⟨_, h⟩ ↦ hp ▸ h, fun h ↦ ⟨by simp [Fin.val_succ], hp.symm ▸ h⟩⟩

/-- The break-index set $\mathcal{M} = \{ k \mid I_{k-1} < C_k,\, 1 < k \le K \}$ (`Def. 1`). -/
noncomputable def breakSet {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) : Finset (Fin K) := by
  classical exact Finset.univ.filter fun k ↦ IsQueueBreak C F fMax k

@[simp, grind =] lemma mem_breakSet {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) (k : Fin K) :
    k ∈ breakSet C F fMax ↔ IsQueueBreak C F fMax k := by classical simp [breakSet]

lemma zero_notMem_breakSet {n : ℕ} (C F : Fin (n + 1) → ℝ) (fMax : ℝ) :
    0 ∉ breakSet C F fMax := by simp

lemma pos_of_mem_breakSet {K : ℕ} {C F : Fin K → ℝ} {fMax : ℝ} {k : Fin K}
    (hk : k ∈ breakSet C F fMax) : 0 < k.val :=
  ((isQueueBreak_def C F fMax k).mp ((mem_breakSet C F fMax k).mp hk)).1

/-- A queue is unbroken (`Def. 1`) when $\mathcal{M} = \emptyset$. -/
def IsUnbrokenQueue {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) : Prop := breakSet C F fMax = ∅
lemma isUnbrokenQueue_def {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) :
    IsUnbrokenQueue C F fMax = (breakSet C F fMax = ∅) := by rfl
@[simp, grind =] lemma isUnbrokenQueue_iff {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) :
    IsUnbrokenQueue C F fMax ↔ ∀ k : Fin K, ¬ IsQueueBreak C F fMax k := by
  simp [isUnbrokenQueue_def, Finset.eq_empty_iff_forall_notMem]

/-- Equivalence of `IsUnbrokenQueue` with Definition 1's max-characterization
$I_{k-1} = \max \{ I_{k-1}, C_k \}$ for all $k > 0$. -/
theorem isUnbrokenQueue_iff_max_eq_left {n : ℕ} (C F : Fin (n + 1) → ℝ) (fMax : ℝ) :
    IsUnbrokenQueue C F fMax ↔
      ∀ j : Fin n, serialCompletion C F fMax j.castSucc =
        max (serialCompletion C F fMax j.castSucc) (C j.succ) := by
  rw [isUnbrokenQueue_iff, Fin.forall_fin_succ]
  simp only [isQueueBreak_zero, not_false_eq_true, true_and, isQueueBreak_succ_iff, not_lt]
  exact forall_congr' fun _ ↦ (eq_comm.trans max_eq_left_iff).symm

/-- A queue is $(M, \mathcal{M})$-broken (`Def. 1`) when $\mathcal{M} = \mathrm{breakSet}(C, F)$
and $M = |\mathcal{M}| + 1$. -/
def IsBrokenQueue {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) (M : ℕ) (ℳ : Finset (Fin K)) : Prop :=
  ℳ = breakSet C F fMax ∧ ℳ.card + 1 = M
lemma isBrokenQueue_def {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) (M : ℕ) (ℳ : Finset (Fin K)) :
    IsBrokenQueue C F fMax M ℳ = (ℳ = breakSet C F fMax ∧ ℳ.card + 1 = M) := by rfl
@[simp, grind =] lemma isBrokenQueue_iff {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) (M : ℕ)
    (ℳ : Finset (Fin K)) : IsBrokenQueue C F fMax M ℳ ↔ ℳ = breakSet C F fMax ∧ ℳ.card + 1 = M :=
  by rfl

/-- Appendix A `M = 2` remark (`main.tex` line 1816): a `(2, ℳ)`-broken queue has `|ℳ| = 1` and
`min ℳ = max ℳ`. -/
theorem isBrokenQueue_two_min_eq_max {K : ℕ} {C F : Fin K → ℝ} {fMax : ℝ} {ℳ : Finset (Fin K)}
    (h : IsBrokenQueue C F fMax 2 ℳ) :
    ℳ.card = 1 ∧ ∀ hne : ℳ.Nonempty, ℳ.min' hne = ℳ.max' hne := by
  have hc : ℳ.card = 1 := by have := (isBrokenQueue_iff C F fMax 2 ℳ).mp h; omega
  refine ⟨hc, fun hne ↦ ?_⟩; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc; simp

/-- If no queue break occurs in `(a, b]`, then `I_b = I_a + ∑_{k ∈ (a, b]} F_k / fMax`
(`Eqs. (11)–(12)`). -/
theorem serialCompletion_eq_add_sum_of_no_break {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) :
    ∀ d (a b : Fin K), b.val - a.val = d → a ≤ b →
      (∀ k, a < k → k ≤ b → k ∉ breakSet C F fMax) →
      serialCompletion C F fMax b =
        serialCompletion C F fMax a + ∑ k ∈ Finset.Ioc a b, F k / fMax
  | 0, a, b, hd, _, _ => by rw [show a = b from Fin.ext (by omega)]; simp
  | d + 1, a, b, hd, hab, hno => by
    have hbpos : 0 < b.val := by omega
    let b' : Fin K := ⟨b.val - 1, by omega⟩
    have hab' : a ≤ b' := Fin.le_def.mpr (by dsimp [b']; omega)
    have hb'lt : b' < b := Fin.lt_def.mpr (by dsimp [b']; omega)
    have ih := serialCompletion_eq_add_sum_of_no_break C F fMax d a b'
      (by dsimp [b']; omega) hab' (fun k h1 h2 ↦ hno k h1 (h2.trans hb'lt.le))
    have hnb := hno b (lt_of_le_of_lt hab' hb'lt) le_rfl
    rw [mem_breakSet, isQueueBreak_def] at hnb; push Not at hnb
    have hb_eq : serialCompletion C F fMax b = serialCompletion C F fMax b' + F b / fMax := by
      rw [serialCompletion_of_val_pos C F fMax hbpos]
      change max (serialCompletion C F fMax b') (C b) + F b / fMax = _
      rw [max_eq_left (hnb hbpos)]
    have hioc : Finset.Ioc a b = insert b (Finset.Ioc a b') := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert, Fin.lt_def, Fin.le_def, b']; omega
    rw [hb_eq, ih, hioc, Finset.sum_insert (by simp [Finset.mem_Ioc, not_le.mpr hb'lt])]; ring

/-- Unbroken queue delay identity `T_K = C_0 + ∑_{k=0}^{K-1} F_k / fMax` (`Eq. (13)`). -/
theorem serialCompletion_last_of_unbroken {n : ℕ} (C F : Fin (n + 1) → ℝ) (fMax : ℝ)
    (hunb : IsUnbrokenQueue C F fMax) :
    serialCompletion C F fMax (Fin.last n) = C 0 + ∑ k : Fin (n + 1), F k / fMax := by
  have heq := serialCompletion_eq_add_sum_of_no_break C F fMax
    ((Fin.last n).val - (0 : Fin (n + 1)).val) 0 (Fin.last n) rfl (Fin.zero_le _)
    (fun k _ _ hk ↦ by
      rw [isUnbrokenQueue_def] at hunb; rw [hunb] at hk; exact (Finset.notMem_empty k hk).elim)
  have hpart : Finset.univ = insert (0 : Fin (n + 1)) (Finset.Ioc 0 (Fin.last n)) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Ioc, Fin.le_last, and_true,
      true_iff]; exact (eq_or_lt_of_le (Fin.zero_le k)).imp Eq.symm id
  rw [heq, serialCompletion_zero, hpart, Finset.sum_insert (by simp)]; ring

lemma serialCompletion_of_mem_breakSet {K : ℕ} {C F : Fin K → ℝ} {fMax : ℝ} {k : Fin K}
    (hk : k ∈ breakSet C F fMax) : serialCompletion C F fMax k = C k + F k / fMax := by
  rcases (isQueueBreak_def C F fMax k).mp ((mem_breakSet C F fMax k).mp hk) with ⟨hpos, hlt⟩
  rw [serialCompletion_of_val_pos C F fMax hpos, max_eq_right hlt.le]

/-- Sub-queue completion formula $I_{q_2} = C_{q_1} + \sum_{k \in [q_1, q_2]} F_k / f_{\max}$
on any unbroken sub-queue $\mathcal{Q} = [q_1, q_2]$ starting at $q_1 = 0$ or $q_1 \in \mathcal{M}$
(`Eqs. (12)–(13)` / `\label{eq:unbrokenQ}`). -/
theorem subqueue_serialCompletion_eq {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ) {q₁ q₂ : Fin K}
    (hq₁ : q₁.val = 0 ∨ q₁ ∈ breakSet C F fMax) (hle : q₁ ≤ q₂)
    (hno : ∀ k, q₁ < k → k ≤ q₂ → k ∉ breakSet C F fMax) :
    serialCompletion C F fMax q₂ = C q₁ + ∑ k ∈ Finset.Icc q₁ q₂, F k / fMax := by
  have heq := serialCompletion_eq_add_sum_of_no_break C F fMax (q₂.val - q₁.val) q₁ q₂ rfl hle hno
  have hbase : serialCompletion C F fMax q₁ = C q₁ + F q₁ / fMax := by
    rcases hq₁ with h0 | hmem
    · cases K with
      | zero => exact q₁.elim0
      | succ n =>
        have hq0 : q₁ = 0 := Fin.ext h0
        subst hq0; exact serialCompletion_zero C F fMax
    · exact serialCompletion_of_mem_breakSet hmem
  have hicc : Finset.Icc q₁ q₂ = insert q₁ (Finset.Ioc q₁ q₂) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    refine ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.imp Eq.symm (fun hlt ↦ ⟨hlt, h2⟩), ?_⟩
    rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨le_rfl, hle⟩
    · exact ⟨h1.le, h2⟩
  rw [heq, hbase, hicc, Finset.sum_insert (by simp)]; ring

/-- Broken-queue total delay formula (`Eq. (14)` / `\label{eq:totBroken}`). -/
theorem serialCompletion_last_of_nonempty_breakSet {n : ℕ} (C F : Fin (n + 1) → ℝ) (fMax : ℝ)
    (hℳ : (breakSet C F fMax).Nonempty) :
    let mMax := (breakSet C F fMax).max' hℳ
    serialCompletion C F fMax (Fin.last n) = C mMax + ∑ k ∈ Finset.Ici mMax, F k / fMax := by
  intro mMax
  have heq := serialCompletion_eq_add_sum_of_no_break C F fMax
    ((Fin.last n).val - mMax.val) mMax (Fin.last n) rfl (Fin.le_last mMax)
    (fun k hgt _ hk ↦ (not_lt_of_ge (Finset.le_max' _ k hk)) hgt)
  have hpart : Finset.Ici mMax = insert mMax (Finset.Ioc mMax (Fin.last n)) := by
    ext k; simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_Ioc, Fin.le_last, and_true]
    exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
  rw [heq, serialCompletion_of_mem_breakSet (Finset.max'_mem _ hℳ), hpart,
    Finset.sum_insert (by simp)]; ring

end BreaksAndReallocation

end Papers.arxiv_2412_14272
