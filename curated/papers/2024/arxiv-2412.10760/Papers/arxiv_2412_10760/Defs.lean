module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Berger, Arman Rouhani, Marc Schröder,
   "Fixed Order Scheduling with Deadlines", arXiv:2412.10760, https://arxiv.org/abs/2412.10760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Fixed Order Scheduling with Deadlines: Core Definitions

This module formalizes the problem model, schedules, optimal machine count `OPT(I)`, and the
greedy First-Fit (`FF`) and Next-Fit (`NF`) algorithms from Section 2 (Preliminaries) of
Andre Berger, Arman Rouhani, and Marc Schröder, *Fixed Order Scheduling with Deadlines*
(`arXiv:2412.10760`).

## Main definitions

* `Papers.arxiv_2412_10760.Instance`: an instance of `P | r_j = r, p_j, d_j, π* | m` on `n`
  jobs indexed by `Fin n` in priority order `0 < 1 < ⋯ < n - 1`.
* `Papers.arxiv_2412_10760.Instance.slack`: the slack `λ_j = d_j - p_j` of job `j`.
* `Papers.arxiv_2412_10760.IsFeasibleSchedule`: feasibility of a schedule `τ : Fin n → α`
  under fixed-order non-preemptive processing without idle time.
* `Papers.arxiv_2412_10760.opt`: the minimum number of open machines `OPT(I)`.
* `Papers.arxiv_2412_10760.ffSchedule`, `Papers.arxiv_2412_10760.ffCount`: the First-Fit
  schedule and its number of open machines `FF(I)`.
* `Papers.arxiv_2412_10760.nfSchedule`, `Papers.arxiv_2412_10760.nfCount`: the Next-Fit
  schedule and its number of open machines `NF(I)`.
* `Papers.arxiv_2412_10760.Instance.sub`: order-preserving restriction to a subinstance.

## Main results

* `opt_le_openMachineCount`, `exists_optimal_surjective_schedule`: exact characterization of
  `OPT(I)`.
* `ffSchedule_isFeasible`, `eq_ffSchedule_of_spec`, `openMachines_ffSchedule`: feasibility,
  uniqueness, and contiguous open machines of First-Fit.
* `ffSchedule_prefix`, `ffSchedule_tailMachines`: prefix invariance and tail-machine restriction
  for First-Fit.
* `nfSchedule_isFeasible`, `eq_nfSchedule_of_spec`, `openMachines_nfSchedule`: feasibility,
  uniqueness, monotonicity, and contiguous open machines of Next-Fit.
-/

public section

namespace Papers.arxiv_2412_10760

/-! ### Problem instances -/

/-- An instance of fixed-order scheduling with common release times and deadlines
`P | r_j = r, p_j, d_j, π* | m` on `n` jobs indexed by `Fin n` in priority order
`0 < 1 < ⋯ < n - 1`. -/
@[ext]
structure Instance (n : ℕ) where
  /-- Processing time `p_j` of job `j`. -/
  p : Fin n → ℕ
  /-- Deadline `d_j` of job `j`. -/
  d : Fin n → ℕ
  /-- Every job has strictly positive processing time (`p_j > 0`). -/
  p_pos : ∀ j, 0 < p j
  /-- Every job's deadline is at least its processing time (`d_j ≥ p_j`). -/
  p_le_d : ∀ j, p j ≤ d j

namespace Instance

/-- Every job has strictly positive deadline (`d_j > 0`). -/
theorem d_pos {n : ℕ} (I : Instance n) (j : Fin n) : 0 < I.d j :=
  lt_of_lt_of_le (I.p_pos j) (I.p_le_d j)

/-- The slack `λ_j = d_j - p_j` of job `j`. -/
def slack {n : ℕ} (I : Instance n) (j : Fin n) : ℕ :=
  I.d j - I.p j

/-- Explicit formula for the slack `λ_j = d_j - p_j`. -/
theorem slack_eq_sub {n : ℕ} (I : Instance n) (j : Fin n) : I.slack j = I.d j - I.p j := by rfl

/-- Adding back the processing time recovers the deadline: `λ_j + p_j = d_j`. -/
theorem slack_add_p {n : ℕ} (I : Instance n) (j : Fin n) : I.slack j + I.p j = I.d j :=
  Nat.sub_add_cancel (I.p_le_d j)

/-- Restrict an instance `I` to a subset of jobs given by an order-preserving embedding
`e : Fin m ↪o Fin n`, preserving their relative priority order. -/
def sub {n m : ℕ} (I : Instance n) (e : Fin m ↪o Fin n) : Instance m where
  p j := I.p (e j)
  d j := I.d (e j)
  p_pos j := I.p_pos (e j)
  p_le_d j := I.p_le_d (e j)

@[simp]
theorem sub_p {n m : ℕ} (I : Instance n) (e : Fin m ↪o Fin n) (j : Fin m) :
    (I.sub e).p j = I.p (e j) := by rfl

@[simp]
theorem sub_d {n m : ℕ} (I : Instance n) (e : Fin m ↪o Fin n) (j : Fin m) :
    (I.sub e).d j = I.d (e j) := by rfl

@[simp]
theorem sub_slack {n m : ℕ} (I : Instance n) (e : Fin m ↪o Fin n) (j : Fin m) :
    (I.sub e).slack j = I.slack (e j) := by rfl

/-- Prefix subinstance on the first `k` jobs (`k ≤ n`). -/
def take {n : ℕ} (I : Instance n) (k : ℕ) (hk : k ≤ n) : Instance k :=
  I.sub (Fin.castLEOrderEmb hk)

/-- `I.take k hk` is the restriction along `Fin.castLEOrderEmb hk`. -/
theorem take_eq_sub {n : ℕ} (I : Instance n) (k : ℕ) (hk : k ≤ n) :
    I.take k hk = I.sub (Fin.castLEOrderEmb hk) := by rfl

@[simp]
theorem take_p {n : ℕ} (I : Instance n) {k : ℕ} (hk : k ≤ n) (j : Fin k) :
    (I.take k hk).p j = I.p (Fin.castLE hk j) := by rfl

@[simp]
theorem take_d {n : ℕ} (I : Instance n) {k : ℕ} (hk : k ≤ n) (j : Fin k) :
    (I.take k hk).d j = I.d (Fin.castLE hk j) := by rfl

/-- Restrict an instance `I` to a `Finset (Fin n)` of jobs in their induced priority order. -/
def restrict {n : ℕ} (I : Instance n) (S : Finset (Fin n)) : Instance S.card :=
  I.sub (S.orderEmbOfFin rfl)

/-- Non-increasing slacks are preserved under order-preserving subinstances. -/
theorem antitone_slack_sub {n m : ℕ} {I : Instance n} (h : Antitone I.slack)
    (e : Fin m ↪o Fin n) : Antitone (I.sub e).slack :=
  fun _ _ hab => h (e.monotone hab)

/-- Non-decreasing slacks are preserved under order-preserving subinstances. -/
theorem monotone_slack_sub {n m : ℕ} {I : Instance n} (h : Monotone I.slack)
    (e : Fin m ↪o Fin n) : Monotone (I.sub e).slack :=
  fun _ _ hab => h (e.monotone hab)

/-- Non-increasing deadlines are preserved under order-preserving subinstances. -/
theorem antitone_d_sub {n m : ℕ} {I : Instance n} (h : Antitone I.d)
    (e : Fin m ↪o Fin n) : Antitone (I.sub e).d :=
  fun _ _ hab => h (e.monotone hab)

/-- Non-increasing slacks are preserved under taking a prefix. -/
theorem antitone_slack_take {n k : ℕ} {I : Instance n} (h : Antitone I.slack) (hk : k ≤ n) :
    Antitone (I.take k hk).slack :=
  antitone_slack_sub h (Fin.castLEOrderEmb hk)

/-- Non-decreasing slacks are preserved under taking a prefix. -/
theorem monotone_slack_take {n k : ℕ} {I : Instance n} (h : Monotone I.slack) (hk : k ≤ n) :
    Monotone (I.take k hk).slack :=
  monotone_slack_sub h (Fin.castLEOrderEmb hk)

/-- Non-increasing deadlines are preserved under taking a prefix. -/
theorem antitone_d_take {n k : ℕ} {I : Instance n} (h : Antitone I.d) (hk : k ≤ n) :
    Antitone (I.take k hk).d :=
  antitone_d_sub h (Fin.castLEOrderEmb hk)

end Instance

/-! ### Schedules, loads, feasibility, and open machines -/

/-- The set of jobs `J_m` assigned to machine `m` by schedule `τ`. -/
def machineJobs {n : ℕ} {α : Type*} [DecidableEq α] (τ : Fin n → α) (m : α) :
    Finset (Fin n) :=
  Finset.univ.filter (fun j => τ j = m)

/-- The total load `L_m = ∑_{j ∈ J_m} p_j` of machine `m` under schedule `τ`. -/
def machineLoad {n : ℕ} {α : Type*} [DecidableEq α] (I : Instance n)
    (τ : Fin n → α) (m : α) : ℕ :=
  ∑ j ∈ machineJobs τ m, I.p j

/-- The load on machine `m` from jobs strictly preceding `j` in priority order:
`∑_{k < j, τ k = m} p_k`. -/
def prefixLoad {n : ℕ} {α : Type*} [DecidableEq α] (I : Instance n)
    (τ : Fin n → α) (j : Fin n) (m : α) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k => k < j ∧ τ k = m), I.p k

/-- The completion time of job `j` under schedule `τ` in fixed-order processing:
`∑_{k ≤ j, τ k = τ j} p_k`. -/
def completionTime {n : ℕ} {α : Type*} [DecidableEq α] (I : Instance n)
    (τ : Fin n → α) (j : Fin n) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k => k ≤ j ∧ τ k = τ j), I.p k

/-- A schedule `τ : Fin n → α` is feasible for `I` if every job completes by its deadline. -/
def IsFeasibleSchedule {n : ℕ} {α : Type*} [DecidableEq α]
    (I : Instance n) (τ : Fin n → α) : Prop :=
  ∀ j : Fin n, completionTime I τ j ≤ I.d j

/-- The set of open machines (machines assigned at least one job) under `τ`. -/
def openMachines {n : ℕ} {α : Type*} [DecidableEq α] (τ : Fin n → α) : Finset α :=
  Finset.univ.image τ

/-- The number of open machines used by schedule `τ`. -/
def openMachineCount {n : ℕ} {α : Type*} [DecidableEq α] (τ : Fin n → α) : ℕ :=
  (openMachines τ).card

/-- Characterization of schedule feasibility. -/
theorem isFeasibleSchedule_iff {n : ℕ} {α : Type*} [DecidableEq α]
    {I : Instance n} {τ : Fin n → α} :
    IsFeasibleSchedule I τ ↔ ∀ j : Fin n, completionTime I τ j ≤ I.d j :=
  Iff.rfl

/-- Every job in a feasible schedule completes by its deadline. -/
theorem IsFeasibleSchedule.le_deadline {n : ℕ} {α : Type*} [DecidableEq α]
    {I : Instance n} {τ : Fin n → α} (h : IsFeasibleSchedule I τ) (j : Fin n) :
    completionTime I τ j ≤ I.d j :=
  h j

/-- Explicit filter characterization of `machineJobs`. -/
theorem machineJobs_eq_filter {n : ℕ} {α : Type*} [DecidableEq α] (τ : Fin n → α) (m : α) :
    machineJobs τ m = Finset.univ.filter (fun j => τ j = m) := by rfl

/-- Explicit sum characterization of `machineLoad`. -/
theorem machineLoad_eq_sum {n : ℕ} {α : Type*} [DecidableEq α] (I : Instance n)
    (τ : Fin n → α) (m : α) :
    machineLoad I τ m = ∑ j ∈ machineJobs τ m, I.p j := by rfl

/-- Explicit sum characterization of `prefixLoad`. -/
theorem prefixLoad_eq_sum {n : ℕ} {α : Type*} [DecidableEq α] (I : Instance n)
    (τ : Fin n → α) (j : Fin n) (m : α) :
    prefixLoad I τ j m = ∑ k ∈ Finset.univ.filter (fun k => k < j ∧ τ k = m), I.p k := by rfl

/-- Explicit sum characterization of `completionTime`. -/
theorem completionTime_eq_sum {n : ℕ} {α : Type*} [DecidableEq α] (I : Instance n)
    (τ : Fin n → α) (j : Fin n) :
    completionTime I τ j = ∑ k ∈ Finset.univ.filter (fun k => k ≤ j ∧ τ k = τ j), I.p k := by rfl

/-- Explicit image characterization of `openMachines`. -/
theorem openMachines_eq_image {n : ℕ} {α : Type*} [DecidableEq α] (τ : Fin n → α) :
    openMachines τ = Finset.univ.image τ := by rfl

/-- Membership in `openMachines τ`. -/
theorem mem_openMachines {n : ℕ} {α : Type*} [DecidableEq α] {τ : Fin n → α} {m : α} :
    m ∈ openMachines τ ↔ ∃ j : Fin n, τ j = m := by
  simp [openMachines]

/-- `openMachineCount τ` is the cardinality of `openMachines τ`. -/
theorem openMachineCount_eq_card {n : ℕ} {α : Type*} [DecidableEq α] (τ : Fin n → α) :
    openMachineCount τ = (openMachines τ).card := by rfl

/-- Monotonicity of `openMachineCount` under inclusion of open-machine sets. -/
theorem openMachineCount_le_of_subset {n : ℕ} {α : Type*} [DecidableEq α]
    {τ₁ τ₂ : Fin n → α} (h : openMachines τ₁ ⊆ openMachines τ₂) :
    openMachineCount τ₁ ≤ openMachineCount τ₂ :=
  Finset.card_le_card h

/-- If two schedules agree on all jobs strictly before `j`, they have equal prefix loads at `j`. -/
theorem prefixLoad_congr {n : ℕ} {α : Type*} [DecidableEq α] (I : Instance n)
    {τ₁ τ₂ : Fin n → α} {j : Fin n} (h : ∀ k < j, τ₁ k = τ₂ k) (m : α) :
    prefixLoad I τ₁ j m = prefixLoad I τ₂ j m := by
  unfold prefixLoad
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hlt, heq⟩ => ⟨hlt, h k hlt ▸ heq⟩, fun ⟨hlt, heq⟩ => ⟨hlt, (h k hlt).symm ▸ heq⟩⟩

theorem mem_machineJobs {n : ℕ} {α : Type*} [DecidableEq α] {τ : Fin n → α} {m : α} {j : Fin n} :
    j ∈ machineJobs τ m ↔ τ j = m := by
  simp [machineJobs]

theorem completionTime_eq_prefixLoad_add {n : ℕ} {α : Type*} [DecidableEq α]
    (I : Instance n) (τ : Fin n → α) (j : Fin n) :
    completionTime I τ j = prefixLoad I τ j (τ j) + I.p j := by
  unfold completionTime prefixLoad
  have hdisj : j ∉ Finset.univ.filter (fun k => k < j ∧ τ k = τ j) := by simp
  have heq : Finset.univ.filter (fun k => k ≤ j ∧ τ k = τ j) =
      insert j (Finset.univ.filter (fun k => k < j ∧ τ k = τ j)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hk, hτ⟩
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, hτ⟩
    · rintro (rfl | ⟨hlt, hτ⟩)
      · exact ⟨le_rfl, rfl⟩
      · exact ⟨hlt.le, hτ⟩
  rw [heq, Finset.sum_insert hdisj, add_comm]

theorem prefixLoad_le_machineLoad {n : ℕ} {α : Type*} [DecidableEq α]
    (I : Instance n) (τ : Fin n → α) (j : Fin n) (m : α) :
    prefixLoad I τ j m ≤ machineLoad I τ m := by
  refine Finset.sum_le_sum_of_subset ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, machineJobs] at hk ⊢
  exact hk.2

theorem prefixLoad_mono {n : ℕ} {α : Type*} [DecidableEq α]
    (I : Instance n) (τ : Fin n → α) {j₁ j₂ : Fin n} (h : j₁ ≤ j₂) (m : α) :
    prefixLoad I τ j₁ m ≤ prefixLoad I τ j₂ m := by
  refine Finset.sum_le_sum_of_subset ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact ⟨lt_of_lt_of_le hk.1 h, hk.2⟩

theorem machineLoad_eq_completionTime_of_max {n : ℕ} {α : Type*} [DecidableEq α]
    (I : Instance n) (τ : Fin n → α) {j : Fin n}
    (hmax : ∀ k, τ k = τ j → k ≤ j) :
    machineLoad I τ (τ j) = completionTime I τ j := by
  unfold machineLoad completionTime machineJobs
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨hmax k h, h⟩, fun h => h.2⟩

theorem machineLoad_eq_prefixLoad_add_suffix {n : ℕ} {α : Type*} [DecidableEq α]
    (I : Instance n) (τ : Fin n → α) (j : Fin n) (m : α) (hne : τ j ≠ m) :
    machineLoad I τ m =
      prefixLoad I τ j m + ∑ k ∈ Finset.univ.filter (fun k => j < k ∧ τ k = m), I.p k := by
  unfold machineLoad prefixLoad machineJobs
  rw [← Finset.sum_union]
  · congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      rcases lt_trichotomy k j with hlt | rfl | hgt
      · exact Or.inl ⟨hlt, h⟩
      · exact absurd h hne
      · exact Or.inr ⟨hgt, h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    exact lt_asymm hk1.1 hk2.1

theorem machineLoad_eq_completionTime_add_suffix {n : ℕ} {α : Type*} [DecidableEq α]
    (I : Instance n) (τ : Fin n → α) (j : Fin n) :
    machineLoad I τ (τ j) =
      completionTime I τ j + ∑ k ∈ Finset.univ.filter (fun k => j < k ∧ τ k = τ j), I.p k := by
  unfold machineLoad completionTime machineJobs
  rw [← Finset.sum_union]
  · congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      rcases le_or_gt k j with hle | hgt
      · exact Or.inl ⟨hle, h⟩
      · exact Or.inr ⟨hgt, h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    exact not_lt_of_ge hk1.1 hk2.1

theorem p_le_machineLoad {n : ℕ} {α : Type*} [DecidableEq α]
    (I : Instance n) (τ : Fin n → α) (j : Fin n) :
    I.p j ≤ machineLoad I τ (τ j) :=
  Finset.single_le_sum (f := I.p) (fun _ _ => Nat.zero_le _) (mem_machineJobs.2 rfl)

theorem sum_openMachines_machineLoad {n : ℕ} {α : Type*} [DecidableEq α]
    (I : Instance n) (τ : Fin n → α) :
    ∑ m ∈ openMachines τ, machineLoad I τ m = ∑ j : Fin n, I.p j := by
  unfold openMachines machineLoad machineJobs
  rw [← Finset.sum_fiberwise_of_maps_to (g := τ)
    (fun j _ => Finset.mem_image_of_mem τ (Finset.mem_univ j))]

theorem sum_machineLoad_eq_total {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (I : Instance n) (τ : Fin n → α) :
    ∑ m : α, machineLoad I τ m = ∑ j : Fin n, I.p j := by
  unfold machineLoad machineJobs
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

theorem sum_range_machineLoad {n : ℕ} (I : Instance n) (τ : Fin n → ℕ)
    {M : ℕ} (hM : ∀ j, τ j < M) :
    ∑ m ∈ Finset.range M, machineLoad I τ m = ∑ j : Fin n, I.p j := by
  unfold machineLoad machineJobs
  exact Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_range.2 (hM j)) _

theorem isFeasibleSchedule_comp_injective {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    {I : Instance n} {τ : Fin n → α} (hτ : IsFeasibleSchedule I τ)
    {f : α → β} (hf : Function.Injective f) :
    IsFeasibleSchedule I (f ∘ τ) := by
  intro j
  have hct : completionTime I (f ∘ τ) j = completionTime I τ j := by
    unfold completionTime
    congr 1
    ext k
    simp [hf.eq_iff]
  rw [hct]
  exact hτ j

theorem openMachineCount_comp_injective {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (τ : Fin n → α) {f : α → β} (hf : Function.Injective f) :
    openMachineCount (f ∘ τ) = openMachineCount τ := by
  unfold openMachineCount openMachines
  rw [Finset.image_comp, Finset.card_image_of_injective _ hf]

theorem isFeasibleSchedule_sub {n m : ℕ} {α : Type*} [DecidableEq α]
    {I : Instance n} {τ : Fin n → α} (hτ : IsFeasibleSchedule I τ)
    (e : Fin m ↪o Fin n) :
    IsFeasibleSchedule (I.sub e) (τ ∘ e) := by
  intro j
  refine le_trans ?_ (hτ (e j))
  unfold completionTime
  calc
    ∑ k ∈ Finset.univ.filter (fun k => k ≤ j ∧ τ (e k) = τ (e j)), I.p (e k)
      = ∑ r ∈ (Finset.univ.filter (fun k => k ≤ j ∧ τ (e k) = τ (e j))).image e, I.p r := by
          rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
    _ ≤ ∑ r ∈ Finset.univ.filter (fun r => r ≤ e j ∧ τ r = τ (e j)), I.p r := by
          refine Finset.sum_le_sum_of_subset ?_
          intro r hr
          rcases Finset.mem_image.1 hr with ⟨k, hk, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact ⟨e.monotone hk.1, hk.2⟩

theorem isFeasibleSchedule_id {n : ℕ} (I : Instance n) :
    IsFeasibleSchedule I (id : Fin n → Fin n) := by
  intro j
  have hfilt : Finset.univ.filter (fun k : Fin n => k ≤ j ∧ k = j) = {j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ le_rfl, h⟩⟩
  unfold completionTime
  simp only [id_eq, hfilt, Finset.sum_singleton]
  exact I.p_le_d j

theorem openMachineCount_id (n : ℕ) : openMachineCount (id : Fin n → Fin n) = n := by
  unfold openMachineCount openMachines
  simp

/-! ### Optimal number of open machines `OPT(I)` -/

/-- The minimum number of open machines `OPT(I)` required by any feasible schedule
`τ : Fin n → Fin n`. -/
noncomputable def opt {n : ℕ} (I : Instance n) : ℕ :=
  sInf { m : ℕ | ∃ τ : Fin n → Fin n, IsFeasibleSchedule I τ ∧ openMachineCount τ = m }

private theorem opt_set_nonempty {n : ℕ} (I : Instance n) :
    { m : ℕ | ∃ τ : Fin n → Fin n, IsFeasibleSchedule I τ ∧ openMachineCount τ = m }.Nonempty :=
  ⟨n, id, isFeasibleSchedule_id I, openMachineCount_id n⟩

/-- There exists an optimal feasible schedule `τ : Fin n → Fin n` achieving `OPT(I)`. -/
theorem exists_optimal_schedule {n : ℕ} (I : Instance n) :
    ∃ τ : Fin n → Fin n, IsFeasibleSchedule I τ ∧ openMachineCount τ = opt I :=
  Nat.sInf_mem (opt_set_nonempty I)

/-- Any feasible schedule on any machine type `α` uses at least `OPT(I)` open machines. -/
theorem opt_le_openMachineCount {n : ℕ} {α : Type*} [DecidableEq α]
    {I : Instance n} {τ : Fin n → α} (hτ : IsFeasibleSchedule I τ) :
    opt I ≤ openMachineCount τ := by
  have hcard : (openMachines τ).card ≤ n := by
    calc (openMachines τ).card = (Finset.univ.image τ).card := rfl
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Fintype.card_fin n
  let e := (openMachines τ).equivFin
  let τ' : Fin n → Fin n := fun j =>
    Fin.castLE hcard (e ⟨τ j, Finset.mem_image_of_mem τ (Finset.mem_univ j)⟩)
  have hfeq : ∀ j₁ j₂, τ' j₁ = τ' j₂ ↔ τ j₁ = τ j₂ := by
    intro j₁ j₂
    simp only [τ', Fin.castLE_inj, EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff]
  have hfeas' : IsFeasibleSchedule I τ' := by
    intro j
    have hct : completionTime I τ' j = completionTime I τ j := by
      unfold completionTime
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfeq]
    rw [hct]
    exact hτ j
  have hcnt' : openMachineCount τ' = openMachineCount τ := by
    unfold openMachineCount
    have himg : openMachines τ' =
        (openMachines τ).attach.image (fun x => Fin.castLE hcard (e x)) := by
      ext y
      simp only [openMachines, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨⟨τ j, Finset.mem_image_of_mem τ (Finset.mem_univ j)⟩, Finset.mem_attach _ _, rfl⟩
      · rintro ⟨⟨a, ha⟩, _, rfl⟩
        rcases Finset.mem_image.1 ha with ⟨j, _, rfl⟩
        exact ⟨j, rfl⟩
    rw [himg, Finset.card_image_of_injective _
      (fun x y hxy => e.injective (Fin.castLE_injective hcard hxy)), Finset.card_attach]
  exact Nat.sInf_le ⟨τ', hfeas', hcnt'⟩

/-- If there is a feasible schedule into `Fin m`, then `OPT(I) ≤ m`. -/
theorem opt_le_of_feasible_fin {n m : ℕ} {I : Instance n} {τ : Fin n → Fin m}
    (hτ : IsFeasibleSchedule I τ) : opt I ≤ m := by
  calc opt I ≤ openMachineCount τ := opt_le_openMachineCount hτ
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = m := Fintype.card_fin m

/-- There exists an optimal feasible schedule `τ : Fin n → Fin (opt I)` that opens every machine
(i.e. `τ` is surjective). -/
theorem exists_optimal_surjective_schedule {n : ℕ} (I : Instance n) :
    ∃ τ : Fin n → Fin (opt I), IsFeasibleSchedule I τ ∧ Function.Surjective τ := by
  obtain ⟨τ₀, hfeas, hcnt⟩ := exists_optimal_schedule I
  let e : { m // m ∈ openMachines τ₀ } ≃ Fin (opt I) :=
    (openMachines τ₀).equivFin.trans (finCongr hcnt)
  let τ : Fin n → Fin (opt I) := fun j =>
    e ⟨τ₀ j, Finset.mem_image_of_mem τ₀ (Finset.mem_univ j)⟩
  refine ⟨τ, ?_, ?_⟩
  · intro j
    have hct : completionTime I τ j = completionTime I τ₀ j := by
      unfold completionTime
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, τ,
        EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff]
    rw [hct]
    exact hfeas j
  · intro i
    have hmem : (e.symm i).val ∈ openMachines τ₀ := (e.symm i).property
    rcases Finset.mem_image.1 hmem with ⟨j, _, hj⟩
    refine ⟨j, ?_⟩
    simp only [τ]
    have : (⟨τ₀ j, Finset.mem_image_of_mem τ₀ (Finset.mem_univ j)⟩ :
        { m // m ∈ openMachines τ₀ }) = e.symm i := Subtype.ext hj
    rw [this, Equiv.apply_symm_apply]

theorem opt_le_n {n : ℕ} (I : Instance n) : opt I ≤ n :=
  opt_le_of_feasible_fin (isFeasibleSchedule_id I)

theorem opt_eq_zero_iff {n : ℕ} (I : Instance n) : opt I = 0 ↔ n = 0 := by
  constructor
  · intro h
    obtain ⟨τ, _, _⟩ := exists_optimal_surjective_schedule I
    by_contra hn
    have h0 : 0 < n := Nat.pos_of_ne_zero hn
    exact Fin.elim0 (h ▸ τ ⟨0, h0⟩)
  · rintro rfl
    exact Nat.le_zero.1 (opt_le_n I)

theorem opt_pos {n : ℕ} (hn : 0 < n) (I : Instance n) : 0 < opt I :=
  Nat.pos_of_ne_zero (mt (opt_eq_zero_iff I).1 (Nat.ne_of_gt hn))

theorem opt_sub_le {n m : ℕ} (I : Instance n) (e : Fin m ↪o Fin n) :
    opt (I.sub e) ≤ opt I := by
  obtain ⟨τ, hfeas, _⟩ := exists_optimal_surjective_schedule I
  exact opt_le_of_feasible_fin (isFeasibleSchedule_sub hfeas e)

theorem opt_take_le {n k : ℕ} (I : Instance n) (hk : k ≤ n) :
    opt (I.take k hk) ≤ opt I :=
  opt_sub_le I (Fin.castLEOrderEmb hk)

theorem opt_sub_le_card_of_maps_to {n m k : ℕ} {I : Instance n} {τ : Fin n → Fin k}
    (hτ : IsFeasibleSchedule I τ) (e : Fin m ↪o Fin n)
    {M : Finset (Fin k)} (hM : ∀ j : Fin m, τ (e j) ∈ M) :
    opt (I.sub e) ≤ M.card := by
  have hfeas := isFeasibleSchedule_sub hτ e
  calc opt (I.sub e) ≤ openMachineCount (τ ∘ e) := opt_le_openMachineCount hfeas
    _ ≤ M.card := by
        refine Finset.card_le_card ?_
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨j, _, rfl⟩
        exact hM j

/-! ### Helper lemma for downward-closed finite sets of natural numbers -/

/-- Any downward-closed finite set of natural numbers is `Finset.range s.card`. -/
theorem finset_eq_range_of_downward_closed {s : Finset ℕ}
    (hdown : ∀ m ∈ s, ∀ m' < m, m' ∈ s) : s = Finset.range s.card := by
  ext x
  rw [Finset.mem_range]
  constructor
  · intro hx
    have hsub : Finset.range (x + 1) ⊆ s := by
      intro y hy
      rw [Finset.mem_range] at hy
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hy) with rfl | hlt
      · exact hx
      · exact hdown x hx y hlt
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  · intro hx
    by_contra hnot
    have hsub : s ⊆ Finset.range x := by
      intro y hy
      rw [Finset.mem_range]
      by_contra hge
      rcases eq_or_lt_of_le (Nat.not_lt.1 hge) with rfl | hlt
      · exact hnot hy
      · exact hnot (hdown y hy x hlt)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega

/-! ### First-Fit (FF) algorithm -/

/-- Recursive assignment of job `j` under First-Fit (`0`-indexed machines): the smallest
machine index `m ≤ j` whose current load plus `p_j` does not exceed `d_j`. -/
private def ffAt {n : ℕ} (I : Instance n) (j : ℕ) (hj : j < n) : ℕ :=
  let prevLoad (m : ℕ) : ℕ :=
    ∑ k : Fin j, if ffAt I k.val (lt_trans k.isLt hj) = m then
      I.p ⟨k.val, lt_trans k.isLt hj⟩ else 0
  ((List.range (j + 1)).find? (fun m => decide (prevLoad m + I.p ⟨j, hj⟩ ≤ I.d ⟨j, hj⟩))).getD j
termination_by j

/-- The schedule `τ : Fin n → ℕ` produced by the First-Fit (`FF`) algorithm. -/
def ffSchedule {n : ℕ} (I : Instance n) (j : Fin n) : ℕ :=
  ffAt I j.val j.isLt

/-- The number of open machines `FF(I)` opened by the First-Fit algorithm. -/
def ffCount {n : ℕ} (I : Instance n) : ℕ :=
  openMachineCount (ffSchedule I)

/-- `ffCount I` is the open-machine count of `ffSchedule I`. -/
theorem ffCount_eq_openMachineCount {n : ℕ} (I : Instance n) :
    ffCount I = openMachineCount (ffSchedule I) := by rfl

private theorem prevLoad_eq_prefixLoad_ff {n : ℕ} (I : Instance n) (j : Fin n) (m : ℕ) :
    (∑ k : Fin j.val, if ffAt I k.val (lt_trans k.isLt j.isLt) = m then
      I.p ⟨k.val, lt_trans k.isLt j.isLt⟩ else 0) = prefixLoad I (ffSchedule I) j m := by
  unfold prefixLoad
  rw [Finset.sum_filter]
  let e : Fin j.val → Fin n := fun k => ⟨k.val, lt_trans k.isLt j.isLt⟩
  have he_inj : Function.Injective e := fun a b h => Fin.ext (by simpa [e] using congrArg Fin.val h)
  have hsum :
      (∑ k : Fin j.val, if ffAt I k.val (lt_trans k.isLt j.isLt) = m then
        I.p ⟨k.val, lt_trans k.isLt j.isLt⟩ else 0) =
      ∑ k ∈ Finset.univ.image e, if k < j ∧ ffSchedule I k = m then I.p k else 0 := by
    rw [Finset.sum_image (fun a _ b _ h => he_inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hlt : e k < j := k.isLt
    simp only [hlt, true_and, ffSchedule, e]
  rw [hsum]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk
  have hnotlt : ¬ k < j := fun hlt => hk ⟨k.val, hlt⟩ (Fin.ext rfl)
  simp [hnotlt]

private theorem exists_empty_machine_le {n : ℕ} (I : Instance n) (j : Fin n) :
    ∃ m ≤ j.val, prefixLoad I (ffSchedule I) j m = 0 := by
  let used : Finset ℕ := (Finset.univ.filter (fun k : Fin n => k < j)).image (ffSchedule I)
  have hcard : used.card ≤ j.val := by
    calc used.card ≤ (Finset.univ.filter (fun k : Fin n => k < j)).card := Finset.card_image_le
      _ ≤ j.val := by
          have : (Finset.univ.filter (fun k : Fin n => k < j)).card = j.val := by
            let e : Fin j.val ↪ Fin n :=
              ⟨fun k => ⟨k.val, lt_trans k.isLt j.isLt⟩, fun a b h => Fin.ext (by simpa using h)⟩
            have hfilt : Finset.univ.filter (fun k : Fin n => k < j) = Finset.univ.map e := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
              constructor
              · intro hk
                exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
              · rintro ⟨a, rfl⟩
                exact a.isLt
            rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
          omega
  have hlt : used.card < (Finset.range (j.val + 1)).card := by
    rw [Finset.card_range]; omega
  obtain ⟨m, hm_range, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨m, Nat.lt_succ_iff.1 (Finset.mem_range.1 hm_range), ?_⟩
  unfold prefixLoad
  apply Finset.sum_eq_zero
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exfalso
  exact hm_not (Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk.1⟩, hk.2⟩)

private theorem ffSchedule_find?_some {n : ℕ} (I : Instance n) (j : Fin n) :
    ∃ m, (List.range (j.val + 1)).find?
      (fun m => decide (prefixLoad I (ffSchedule I) j m + I.p j ≤ I.d j)) = some m := by
  obtain ⟨m₀, hm₀_le, hm₀_zero⟩ := exists_empty_machine_le I j
  have hex : ∃ m ∈ List.range (j.val + 1),
      decide (prefixLoad I (ffSchedule I) j m + I.p j ≤ I.d j) = true := by
    refine ⟨m₀, List.mem_range.2 (Nat.lt_succ_of_le hm₀_le), decide_eq_true ?_⟩
    rw [hm₀_zero, zero_add]
    exact I.p_le_d j
  cases h : (List.range (j.val + 1)).find?
      (fun m => decide (prefixLoad I (ffSchedule I) j m + I.p j ≤ I.d j)) with
  | none =>
    rcases hex with ⟨m₀, hm₀_mem, hm₀_sat⟩
    exact absurd hm₀_sat (by simp [List.find?_eq_none.1 h m₀ hm₀_mem])
  | some m => exact ⟨m, rfl⟩

private theorem ffSchedule_eq_find? {n : ℕ} (I : Instance n) (j : Fin n) :
    ffSchedule I j =
      ((List.range (j.val + 1)).find?
        (fun m => decide (prefixLoad I (ffSchedule I) j m + I.p j ≤ I.d j))).getD j.val := by
  change ffAt I j.val j.isLt = _
  rw [ffAt]
  congr 1
  congr 1
  funext m
  simp only [prevLoad_eq_prefixLoad_ff I j m]

/-- First-Fit assigns job `j` to a machine where it meets its deadline. -/
theorem ffSchedule_fit {n : ℕ} (I : Instance n) (j : Fin n) :
    prefixLoad I (ffSchedule I) j (ffSchedule I j) + I.p j ≤ I.d j := by
  obtain ⟨m, hm⟩ := ffSchedule_find?_some I j
  have hval : ffSchedule I j = m := by rw [ffSchedule_eq_find?, hm]; rfl
  rw [hval]
  have hsat := List.find?_some
    (p := fun m => decide (prefixLoad I (ffSchedule I) j m + I.p j ≤ I.d j)) hm
  exact of_decide_eq_true hsat

/-- The First-Fit schedule is always feasible. -/
theorem ffSchedule_isFeasible {n : ℕ} (I : Instance n) :
    IsFeasibleSchedule I (ffSchedule I) := by
  intro j
  rw [completionTime_eq_prefixLoad_add]
  exact ffSchedule_fit I j

/-- First-Fit rejects job `j` on every machine with index strictly smaller than `ffSchedule I j`. -/
theorem ffSchedule_minimal {n : ℕ} (I : Instance n) (j : Fin n) {m : ℕ}
    (hm : m < ffSchedule I j) :
    I.d j < prefixLoad I (ffSchedule I) j m + I.p j := by
  obtain ⟨m₀, hm₀⟩ := ffSchedule_find?_some I j
  have hval : ffSchedule I j = m₀ := by rw [ffSchedule_eq_find?, hm₀]; rfl
  rw [hval] at hm
  have hm₀_mem : m₀ ∈ List.range (j.val + 1) := List.mem_of_find?_eq_some hm₀
  have hm₀_lt : m₀ < j.val + 1 := List.mem_range.1 hm₀_mem
  have hlt_range : m < j.val + 1 := lt_trans hm hm₀_lt
  have hnot := List.find?_eq_some_iff_append.1 hm₀
  rcases hnot with ⟨_, xs, ys, hsplit, hnone⟩
  have hidx_len : xs.length = m₀ := by
    have hlen : (List.range (j.val + 1))[xs.length]? = some m₀ := by
      rw [hsplit]
      simp
    rw [List.getElem?_range (by
      have := congrArg List.length hsplit
      simp only [List.length_range, List.length_append, List.length_cons] at this
      omega)] at hlen
    exact Option.some.inj hlen
  have hm_in_xs : m ∈ xs := by
    have hget : (List.range (j.val + 1))[m]? = some m := List.getElem?_range hlt_range
    rw [hsplit, List.getElem?_append_left (by omega)] at hget
    exact List.mem_of_getElem? hget
  have hfalse : decide (prefixLoad I (ffSchedule I) j m + I.p j ≤ I.d j) = false :=
    Bool.eq_false_iff.2 (fun ht => absurd ht (by simpa using hnone m hm_in_xs))
  exact Nat.lt_of_not_le (of_decide_eq_false hfalse)

/-- First-Fit assigns job `j` to a machine of index at most `j.val`. -/
theorem ffSchedule_le_val {n : ℕ} (I : Instance n) (j : Fin n) :
    ffSchedule I j ≤ j.val := by
  obtain ⟨m, hm⟩ := ffSchedule_find?_some I j
  have hval : ffSchedule I j = m := by rw [ffSchedule_eq_find?, hm]; rfl
  rw [hval]
  exact Nat.lt_succ_iff.1 (List.mem_range.1 (List.mem_of_find?_eq_some hm))

/-- First-Fit assigns every job to a machine of index `< n`. -/
theorem ffSchedule_lt {n : ℕ} (I : Instance n) (j : Fin n) :
    ffSchedule I j < n :=
  lt_of_le_of_lt (ffSchedule_le_val I j) j.isLt

/-- Uniqueness of First-Fit: any schedule `τ : Fin n → ℕ` satisfying the fit and minimality
conditions coincides with `ffSchedule I`. -/
theorem eq_ffSchedule_of_spec {n : ℕ} (I : Instance n) (τ : Fin n → ℕ)
    (hfit : ∀ j, prefixLoad I τ j (τ j) + I.p j ≤ I.d j)
    (hmin : ∀ j m, m < τ j → I.d j < prefixLoad I τ j m + I.p j) :
    τ = ffSchedule I := by
  funext j
  rcases j with ⟨j, hj⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hpl : ∀ m, prefixLoad I τ ⟨j, hj⟩ m = prefixLoad I (ffSchedule I) ⟨j, hj⟩ m := by
      intro m
      unfold prefixLoad
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hlt, h⟩ => ⟨hlt, (ih k.val hlt k.isLt) ▸ h⟩,
        fun ⟨hlt, h⟩ => ⟨hlt, (ih k.val hlt k.isLt).symm ▸ h⟩⟩
    rcases lt_trichotomy (τ ⟨j, hj⟩) (ffSchedule I ⟨j, hj⟩) with hlt | heq | hgt
    · have h1 := ffSchedule_minimal I ⟨j, hj⟩ hlt
      have h2 := hfit ⟨j, hj⟩
      rw [hpl] at h2
      omega
    · exact heq
    · have h1 := hmin ⟨j, hj⟩ (ffSchedule I ⟨j, hj⟩) hgt
      have h2 := ffSchedule_fit I ⟨j, hj⟩
      rw [hpl] at h1
      omega

/-- Every machine with index smaller than `ffSchedule I j` already carries a job before `j`. -/
theorem exists_lt_ffSchedule_eq {n : ℕ} (I : Instance n) (j : Fin n) {m : ℕ}
    (hm : m < ffSchedule I j) :
    ∃ k < j, ffSchedule I k = m := by
  have hrej := ffSchedule_minimal I j hm
  have hpos : 0 < prefixLoad I (ffSchedule I) j m := by
    have := I.p_le_d j
    omega
  by_contra hnone
  push Not at hnone
  have hzero : prefixLoad I (ffSchedule I) j m = 0 := by
    unfold prefixLoad
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact absurd hk.2 (hnone k hk.1)
  omega

/-- The open machines of First-Fit form the contiguous prefix `Finset.range (ffCount I)`. -/
theorem openMachines_ffSchedule {n : ℕ} (I : Instance n) :
    openMachines (ffSchedule I) = Finset.range (ffCount I) := by
  refine finset_eq_range_of_downward_closed fun m hm m' hm' => ?_
  rcases Finset.mem_image.1 hm with ⟨j, _, rfl⟩
  obtain ⟨k, _, hk⟩ := exists_lt_ffSchedule_eq I j hm'
  exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩

/-- Every job is assigned by First-Fit to a machine `< ffCount I`. -/
theorem ffSchedule_lt_ffCount {n : ℕ} (I : Instance n) (j : Fin n) :
    ffSchedule I j < ffCount I := by
  rw [← Finset.mem_range, ← openMachines_ffSchedule]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- Every machine `< ffCount I` is assigned at least one job by First-Fit. -/
theorem exists_ffSchedule_eq {n : ℕ} (I : Instance n) {m : ℕ} (hm : m < ffCount I) :
    ∃ j : Fin n, ffSchedule I j = m := by
  rw [← Finset.mem_range, ← openMachines_ffSchedule] at hm
  rcases Finset.mem_image.1 hm with ⟨j, _, hj⟩
  exact ⟨j, hj⟩

/-- Total load across machines `0, ..., ffCount I - 1` equals the sum of all processing times. -/
theorem sum_ffCount_machineLoad {n : ℕ} (I : Instance n) :
    ∑ m ∈ Finset.range (ffCount I), machineLoad I (ffSchedule I) m = ∑ j : Fin n, I.p j :=
  sum_range_machineLoad I (ffSchedule I) (ffSchedule_lt_ffCount I)

/-- `OPT(I) ≤ FF(I)`. -/
theorem opt_le_ffCount {n : ℕ} (I : Instance n) : opt I ≤ ffCount I :=
  opt_le_openMachineCount (ffSchedule_isFeasible I)

/-- `FF(I) ≤ n`. -/
theorem ffCount_le_n {n : ℕ} (I : Instance n) : ffCount I ≤ n := by
  calc ffCount I = (openMachines (ffSchedule I)).card := rfl
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := Fintype.card_fin n

/-- `FF(I) = 0 ↔ n = 0`. -/
theorem ffCount_eq_zero_iff {n : ℕ} (I : Instance n) : ffCount I = 0 ↔ n = 0 := by
  constructor
  · intro h
    have := opt_le_ffCount I
    rw [h] at this
    exact (opt_eq_zero_iff I).1 (Nat.le_zero.1 this)
  · rintro rfl
    exact Nat.le_zero.1 (ffCount_le_n I)

/-- If `OPT(I) = 1`, then First-Fit schedules every job on machine `0`. -/
theorem ffSchedule_eq_zero_of_opt_eq_one {n : ℕ} {I : Instance n} (hopt : opt I = 1) (j : Fin n) :
    ffSchedule I j = 0 := by
  obtain ⟨τ, hfeas, _⟩ := exists_optimal_surjective_schedule I
  have heq : (fun _ : Fin n => (0 : ℕ)) = ffSchedule I := by
    refine eq_ffSchedule_of_spec I (fun _ => 0) (fun k => ?_) (fun _ _ hm => by omega)
    have hct := hfeas k
    have hsame : prefixLoad I (fun _ => 0) k 0 + I.p k = completionTime I τ k := by
      rw [← completionTime_eq_prefixLoad_add]
      unfold completionTime
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact ⟨fun h => ⟨h, Fin.ext (by have := (τ r).isLt; have := (τ k).isLt; omega)⟩,
        fun h => h.1⟩
    omega
  exact (congrFun heq j).symm

/-- If `OPT(I) = 1`, then `FF(I) = 1`. -/
theorem ffCount_eq_one_of_opt_eq_one {n : ℕ} {I : Instance n} (hopt : opt I = 1) :
    ffCount I = 1 := by
  have hn : n ≠ 0 := by
    intro h0
    have := (opt_eq_zero_iff I).2 h0
    omega
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  unfold ffCount openMachineCount openMachines
  have himg : Finset.univ.image (ffSchedule I) = {0} := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      exact ffSchedule_eq_zero_of_opt_eq_one hopt j
    · rintro rfl
      exact ⟨⟨0, hpos⟩, ffSchedule_eq_zero_of_opt_eq_one hopt ⟨0, hpos⟩⟩
  rw [himg, Finset.card_singleton]

/-- Prefix invariance of First-Fit: running FF on the first `k` jobs yields the exact same
assignments as restricting `ffSchedule I` to the first `k` jobs. -/
theorem ffSchedule_take {n k : ℕ} (I : Instance n) (hk : k ≤ n) (j : Fin k) :
    ffSchedule (I.take k hk) j = ffSchedule I (Fin.castLE hk j) := by
  have hpl : ∀ (r : Fin k) (m : ℕ),
      prefixLoad (I.take k hk) (fun x => ffSchedule I (Fin.castLE hk x)) r m =
      prefixLoad I (ffSchedule I) (Fin.castLE hk r) m := by
    intro r m
    unfold prefixLoad
    simp only [Instance.take_p]
    let e : Fin k ↪o Fin n := Fin.castLEOrderEmb hk
    have hsum := Finset.sum_image (f := I.p)
      (s := Finset.univ.filter (fun x : Fin k => x < r ∧ ffSchedule I (Fin.castLE hk x) = m))
      (g := e) (fun _ _ _ _ h => e.injective h)
    have hsum' :
        ∑ x ∈ Finset.univ.filter (fun x : Fin k => x < r ∧ ffSchedule I (Fin.castLE hk x) = m),
          I.p (Fin.castLE hk x) =
        ∑ x ∈ (Finset.univ.filter
          (fun x : Fin k => x < r ∧ ffSchedule I (Fin.castLE hk x) = m)).image e, I.p x :=
      hsum.symm
    rw [hsum']
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, e,
      Fin.castLEOrderEmb_apply]
    constructor
    · rintro ⟨a, ⟨hlt, hm⟩, rfl⟩
      exact ⟨hlt, hm⟩
    · rintro ⟨hlt, hm⟩
      have hx_lt : x.val < k := lt_trans hlt r.isLt
      exact ⟨⟨x.val, hx_lt⟩, ⟨hlt, hm⟩, Fin.ext rfl⟩
  have heq : (fun x : Fin k => ffSchedule I (Fin.castLE hk x)) = ffSchedule (I.take k hk) := by
    refine eq_ffSchedule_of_spec (I.take k hk) _ (fun r => ?_) (fun r m hm => ?_)
    · rw [hpl]
      exact ffSchedule_fit I (Fin.castLE hk r)
    · rw [hpl]
      exact ffSchedule_minimal I (Fin.castLE hk r) hm
  exact (congrFun heq j).symm

/-- Taking a prefix of jobs cannot increase the number of First-Fit machines. -/
theorem ffCount_take_le {n k : ℕ} (I : Instance n) (hk : k ≤ n) :
    ffCount (I.take k hk) ≤ ffCount I := by
  unfold ffCount openMachineCount openMachines
  refine Finset.card_le_card ?_
  intro m hm
  rcases Finset.mem_image.1 hm with ⟨j, _, rfl⟩
  rw [ffSchedule_take]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Minimal-prefix reduction for First-Fit: whenever `0 < t ≤ FF(I)`, there exists a prefix
`I.take k hk` (`0 < k ≤ n`) with `FF(I.take k hk) = t` whose last job is the unique job
assigned to machine `t - 1`. -/
theorem exists_minimal_prefix_ffCount {n t : ℕ} (I : Instance n) (ht : 0 < t)
    (hle : t ≤ ffCount I) :
    ∃ (k : ℕ) (hk : k ≤ n), 0 < k ∧
      ffCount (I.take k hk) = t ∧
      (∀ j : Fin k, ffSchedule (I.take k hk) j = t - 1 ↔ j.val = k - 1) := by
  have hex : ∃ j : Fin n, ffSchedule I j = t - 1 := exists_ffSchedule_eq I (by omega)
  let S : Finset (Fin n) := Finset.univ.filter (fun j => ffSchedule I j = t - 1)
  have hS : S.Nonempty := by
    rcases hex with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  let j₀ : Fin n := S.min' hS
  have hj₀_eq : ffSchedule I j₀ = t - 1 := (Finset.mem_filter.1 (Finset.min'_mem S hS)).2
  have hj₀_min : ∀ j : Fin n, ffSchedule I j = t - 1 → j₀ ≤ j :=
    fun j hj => Finset.min'_le S j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  refine ⟨j₀.val + 1, Nat.succ_le_of_lt j₀.isLt, Nat.succ_pos _, ?_, ?_⟩
  · have hlt_all : ∀ j : Fin (j₀.val + 1), j.val < j₀.val →
        ffSchedule (I.take (j₀.val + 1) (Nat.succ_le_of_lt j₀.isLt)) j < t - 1 := by
      intro j hj
      rw [ffSchedule_take]
      by_contra hge
      rcases eq_or_lt_of_le (Nat.not_lt.1 hge) with heq | hgt
      · have hle' := hj₀_min (Fin.castLE _ j) heq.symm
        change j₀.val ≤ j.val at hle'
        omega
      · obtain ⟨r, hr_lt, hr_eq⟩ := exists_lt_ffSchedule_eq I (Fin.castLE _ j) hgt
        have hle' := hj₀_min r hr_eq
        have hr_val : r.val < j.val := hr_lt
        change j₀.val ≤ r.val at hle'
        omega
    have hlast : ffSchedule (I.take (j₀.val + 1) (Nat.succ_le_of_lt j₀.isLt))
        ⟨j₀.val, Nat.lt_succ_self _⟩ = t - 1 := by
      rw [ffSchedule_take]
      exact hj₀_eq
    have hle_t : ffCount (I.take (j₀.val + 1) (Nat.succ_le_of_lt j₀.isLt)) ≤ t := by
      rw [← Finset.card_range t]
      unfold ffCount openMachineCount
      rw [openMachines_ffSchedule]
      refine Finset.card_le_card ?_
      rw [← openMachines_ffSchedule]
      intro m hm
      rcases Finset.mem_image.1 hm with ⟨j, _, rfl⟩
      rw [Finset.mem_range]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 j.isLt) with hlt | heq
      · have := hlt_all j hlt
        omega
      · have : j = ⟨j₀.val, Nat.lt_succ_self _⟩ := Fin.ext heq
        rw [this, hlast]
        omega
    have hge_t : t ≤ ffCount (I.take (j₀.val + 1) (Nat.succ_le_of_lt j₀.isLt)) := by
      have := ffSchedule_lt_ffCount (I.take (j₀.val + 1) (Nat.succ_le_of_lt j₀.isLt))
        ⟨j₀.val, Nat.lt_succ_self _⟩
      rw [hlast] at this
      omega
    omega
  · intro j
    rw [ffSchedule_take]
    simp only [Nat.add_sub_cancel]
    constructor
    · intro h
      have hle' := hj₀_min (Fin.castLE _ j) h
      change j₀.val ≤ j.val at hle'
      omega
    · intro h
      have : Fin.castLE (Nat.succ_le_of_lt j₀.isLt) j = j₀ := Fin.ext h
      rw [this]
      exact hj₀_eq

/-- Tail-machine restriction for First-Fit: restricting `I` to the jobs placed on machines `≥ q`
produces a subinstance whose First-Fit schedule is literally shifted down by `q`. -/
theorem ffSchedule_tailMachines {n : ℕ} (I : Instance n) (q : ℕ) :
    let S := Finset.univ.filter (fun j : Fin n => q ≤ ffSchedule I j)
    let e := S.orderEmbOfFin rfl
    ∀ j : Fin S.card, ffSchedule (I.sub e) j = ffSchedule I (e j) - q := by
  intro S e
  let τ' : Fin S.card → ℕ := fun j => ffSchedule I (e j) - q
  have he_mem : ∀ j : Fin S.card, q ≤ ffSchedule I (e j) := fun j =>
    (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem S rfl j)).2
  have hpl : ∀ (j : Fin S.card) (m : ℕ),
      prefixLoad (I.sub e) τ' j m = prefixLoad I (ffSchedule I) (e j) (m + q) := by
    intro j m
    unfold prefixLoad
    simp only [Instance.sub_p]
    have hsum := Finset.sum_image (f := I.p)
      (s := Finset.univ.filter (fun k : Fin S.card => k < j ∧ τ' k = m))
      (g := e) (fun _ _ _ _ h => e.injective h)
    rw [← hsum]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, ⟨hk_lt, hk_eq⟩, rfl⟩
      have hge := he_mem k
      refine ⟨e.strictMono hk_lt, ?_⟩
      change ffSchedule I (e k) - q = m at hk_eq
      omega
    · rintro ⟨hx_lt, hx_eq⟩
      have hxS : x ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
      have hx_range : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hxS
      rcases hx_range with ⟨k, rfl⟩
      refine ⟨k, ⟨e.lt_iff_lt.1 hx_lt, ?_⟩, rfl⟩
      change ffSchedule I (e k) - q = m
      omega
  have heq : τ' = ffSchedule (I.sub e) := by
    refine eq_ffSchedule_of_spec (I.sub e) τ' (fun j => ?_) (fun j m hm => ?_)
    · rw [hpl]
      have hge := he_mem j
      have hsub : τ' j + q = ffSchedule I (e j) := by
        change ffSchedule I (e j) - q + q = ffSchedule I (e j)
        omega
      rw [hsub]
      exact ffSchedule_fit I (e j)
    · rw [hpl]
      have hge := he_mem j
      have hlt : m + q < ffSchedule I (e j) := by
        change m < ffSchedule I (e j) - q at hm
        omega
      exact ffSchedule_minimal I (e j) hlt
  intro j
  exact (congrFun heq j).symm

/-- When `q ≤ FF(I)`, restricting `I` to jobs assigned by First-Fit to machines `≥ q` uses
exact `FF(I) - q` First-Fit machines. -/
theorem ffCount_tailMachines {n : ℕ} (I : Instance n) {q : ℕ} (hq : q ≤ ffCount I) :
    let S := Finset.univ.filter (fun j : Fin n => q ≤ ffSchedule I j)
    let e := S.orderEmbOfFin rfl
    ffCount (I.sub e) = ffCount I - q := by
  intro S e
  have hsched : ∀ j : Fin S.card, ffSchedule (I.sub e) j = ffSchedule I (e j) - q :=
    ffSchedule_tailMachines I q
  have himg : openMachines (ffSchedule (I.sub e)) = Finset.range (ffCount I - q) := by
    ext m
    simp only [openMachines, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      rw [hsched j]
      have hlt := ffSchedule_lt_ffCount I (e j)
      have hge : q ≤ ffSchedule I (e j) :=
        (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem S rfl j)).2
      omega
    · intro hm
      obtain ⟨x, hx⟩ := exists_ffSchedule_eq I (show m + q < ffCount I by omega)
      have hxS : x ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
      have hx_range : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hxS
      rcases hx_range with ⟨j, rfl⟩
      refine ⟨j, ?_⟩
      rw [hsched j, hx]
      omega
  change (openMachines (ffSchedule (I.sub e))).card = ffCount I - q
  rw [himg, Finset.card_range]

/-! ### Next-Fit (NF) algorithm -/

/-- Recursive assignment of job `j` under Next-Fit (`0`-indexed machines): job `0` goes to
machine `0`, and job `j + 1` stays on the last open machine `nfAt I j` if it fits and
otherwise opens `nfAt I j + 1`. -/
private def nfAt {n : ℕ} (I : Instance n) : (j : ℕ) → (hj : j < n) → ℕ
  | 0, _ => 0
  | j + 1, hj =>
    let prev := nfAt I j (Nat.lt_of_succ_lt hj)
    let prevLoad :=
      ∑ k : Fin (j + 1), if nfAt I k.val (lt_trans k.isLt hj) = prev then
        I.p ⟨k.val, lt_trans k.isLt hj⟩ else 0
    if prevLoad + I.p ⟨j + 1, hj⟩ ≤ I.d ⟨j + 1, hj⟩ then prev else prev + 1

/-- The schedule `τ : Fin n → ℕ` produced by the Next-Fit (`NF`) algorithm. -/
def nfSchedule {n : ℕ} (I : Instance n) (j : Fin n) : ℕ :=
  nfAt I j.val j.isLt

/-- The number of open machines `NF(I)` opened by the Next-Fit algorithm. -/
def nfCount {n : ℕ} (I : Instance n) : ℕ :=
  openMachineCount (nfSchedule I)

/-- `nfCount I` is the open-machine count of `nfSchedule I`. -/
theorem nfCount_eq_openMachineCount {n : ℕ} (I : Instance n) :
    nfCount I = openMachineCount (nfSchedule I) := by rfl

private theorem prevLoad_eq_prefixLoad_nf {n : ℕ} (I : Instance n) (j : Fin n) (m : ℕ) :
    (∑ k : Fin j.val, if nfAt I k.val (lt_trans k.isLt j.isLt) = m then
      I.p ⟨k.val, lt_trans k.isLt j.isLt⟩ else 0) = prefixLoad I (nfSchedule I) j m := by
  unfold prefixLoad
  rw [Finset.sum_filter]
  let e : Fin j.val → Fin n := fun k => ⟨k.val, lt_trans k.isLt j.isLt⟩
  have he_inj : Function.Injective e := fun a b h => Fin.ext (by simpa [e] using congrArg Fin.val h)
  have hsum :
      (∑ k : Fin j.val, if nfAt I k.val (lt_trans k.isLt j.isLt) = m then
        I.p ⟨k.val, lt_trans k.isLt j.isLt⟩ else 0) =
      ∑ k ∈ Finset.univ.image e, if k < j ∧ nfSchedule I k = m then I.p k else 0 := by
    rw [Finset.sum_image (fun a _ b _ h => he_inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hlt : e k < j := k.isLt
    simp only [hlt, true_and, nfSchedule, e]
  rw [hsum]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk
  have hnotlt : ¬ k < j := fun hlt => hk ⟨k.val, hlt⟩ (Fin.ext rfl)
  simp [hnotlt]

/-- Next-Fit assigns job `0` to machine `0`. -/
theorem nfSchedule_zero {n : ℕ} (I : Instance n) (h : 0 < n) :
    nfSchedule I ⟨0, h⟩ = 0 := by
  unfold nfSchedule nfAt
  rfl

/-- Step recurrence of Next-Fit at job `j + 1`. -/
theorem nfSchedule_succ {n : ℕ} (I : Instance n) {j : ℕ} (hj : j + 1 < n) :
    nfSchedule I ⟨j + 1, hj⟩ =
      if prefixLoad I (nfSchedule I) ⟨j + 1, hj⟩ (nfSchedule I ⟨j, Nat.lt_of_succ_lt hj⟩) +
          I.p ⟨j + 1, hj⟩ ≤ I.d ⟨j + 1, hj⟩
      then nfSchedule I ⟨j, Nat.lt_of_succ_lt hj⟩
      else nfSchedule I ⟨j, Nat.lt_of_succ_lt hj⟩ + 1 := by
  change nfAt I (j + 1) hj = _
  rw [nfAt]
  simp only [prevLoad_eq_prefixLoad_nf I ⟨j + 1, hj⟩ (nfAt I j (Nat.lt_of_succ_lt hj))]
  rfl

/-- Next-Fit machine indices are non-decreasing in job priority order. -/
theorem nfSchedule_monotone {n : ℕ} (I : Instance n) : Monotone (nfSchedule I) := by
  intro a b hab
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  change a ≤ b at hab
  induction b with
  | zero =>
    have : a = 0 := Nat.le_zero.1 hab
    subst this
    exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hle : a ≤ b := Nat.lt_succ_iff.1 hlt
      have h1 := ih (Nat.lt_of_succ_lt hb) hle
      have h2 : nfSchedule I ⟨b, Nat.lt_of_succ_lt hb⟩ ≤ nfSchedule I ⟨b + 1, hb⟩ := by
        rw [nfSchedule_succ]
        split_ifs <;> omega
      exact le_trans h1 h2

/-- When Next-Fit opens a new machine at job `j + 1`, its prefix load before `j + 1` is `0`. -/
theorem nfSchedule_fit {n : ℕ} (I : Instance n) (j : Fin n) :
    prefixLoad I (nfSchedule I) j (nfSchedule I j) + I.p j ≤ I.d j := by
  rcases j with ⟨j, hj⟩
  cases j with
  | zero =>
    have hzero : prefixLoad I (nfSchedule I) ⟨0, hj⟩ 0 = 0 := by
      unfold prefixLoad
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact absurd hk.1 (Nat.not_lt_zero k.val)
    rw [nfSchedule_zero, hzero, zero_add]
    exact I.p_le_d ⟨0, hj⟩
  | succ j =>
    rw [nfSchedule_succ]
    split_ifs with hfit
    · exact hfit
    · have hzero : prefixLoad I (nfSchedule I) ⟨j + 1, hj⟩
          (nfSchedule I ⟨j, Nat.lt_of_succ_lt hj⟩ + 1) = 0 := by
        unfold prefixLoad
        apply Finset.sum_eq_zero
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hle : k ≤ ⟨j, Nat.lt_of_succ_lt hj⟩ := Nat.lt_succ_iff.1 hk.1
        have hmono := nfSchedule_monotone I hle
        omega
      rw [hzero, zero_add]
      exact I.p_le_d ⟨j + 1, hj⟩

/-- The Next-Fit schedule is always feasible. -/
theorem nfSchedule_isFeasible {n : ℕ} (I : Instance n) :
    IsFeasibleSchedule I (nfSchedule I) := by
  intro j
  rw [completionTime_eq_prefixLoad_add]
  exact nfSchedule_fit I j

/-- Uniqueness of Next-Fit from its initial condition and step recurrence. -/
theorem eq_nfSchedule_of_spec {n : ℕ} (I : Instance n) (τ : Fin n → ℕ)
    (h0 : ∀ h : 0 < n, τ ⟨0, h⟩ = 0)
    (hsucc : ∀ (j : ℕ) (hj : j + 1 < n),
      τ ⟨j + 1, hj⟩ =
        if prefixLoad I τ ⟨j + 1, hj⟩ (τ ⟨j, Nat.lt_of_succ_lt hj⟩) +
            I.p ⟨j + 1, hj⟩ ≤ I.d ⟨j + 1, hj⟩
        then τ ⟨j, Nat.lt_of_succ_lt hj⟩
        else τ ⟨j, Nat.lt_of_succ_lt hj⟩ + 1) :
    τ = nfSchedule I := by
  funext j
  rcases j with ⟨j, hj⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => rw [h0 hj, nfSchedule_zero]
    | succ j =>
      have hpl : ∀ m, prefixLoad I τ ⟨j + 1, hj⟩ m =
          prefixLoad I (nfSchedule I) ⟨j + 1, hj⟩ m := by
        intro m
        unfold prefixLoad
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hlt, h⟩ => ⟨hlt, (ih k.val hlt k.isLt) ▸ h⟩,
          fun ⟨hlt, h⟩ => ⟨hlt, (ih k.val hlt k.isLt).symm ▸ h⟩⟩
      have hprev : τ ⟨j, Nat.lt_of_succ_lt hj⟩ = nfSchedule I ⟨j, Nat.lt_of_succ_lt hj⟩ :=
        ih j (Nat.lt_succ_self j) (Nat.lt_of_succ_lt hj)
      rw [hsucc j hj, nfSchedule_succ I hj, hprev, hpl]

/-- The open machines of Next-Fit form the contiguous prefix `Finset.range (nfCount I)`. -/
theorem openMachines_nfSchedule {n : ℕ} (I : Instance n) :
    openMachines (nfSchedule I) = Finset.range (nfCount I) := by
  refine finset_eq_range_of_downward_closed fun m hm m' hm' => ?_
  rcases Finset.mem_image.1 hm with ⟨⟨j, hj⟩, -, rfl⟩
  clear hm
  induction j generalizing m' with
  | zero =>
    rw [nfSchedule_zero] at hm'
    exact absurd hm' (Nat.not_lt_zero _)
  | succ j ih =>
    have hstep := nfSchedule_succ I hj
    have hstep_le : nfSchedule I ⟨j + 1, hj⟩ ≤ nfSchedule I ⟨j, Nat.lt_of_succ_lt hj⟩ + 1 := by
      rw [hstep]; split_ifs <;> omega
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (lt_of_lt_of_le hm' hstep_le)) with hlt | heq
    · exact ih m' (Nat.lt_of_succ_lt hj) hlt
    · rw [heq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin n))

/-- `OPT(I) ≤ NF(I)`. -/
theorem opt_le_nfCount {n : ℕ} (I : Instance n) : opt I ≤ nfCount I :=
  opt_le_openMachineCount (nfSchedule_isFeasible I)

end Papers.arxiv_2412_10760
