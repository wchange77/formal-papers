module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederick Tang, Fareed Sheriff, Andrew
   Wang, "Online variable-weight scheduling with preempting on jobs with linear and exponential
   penalties", arXiv:2301.10377, https://arxiv.org/abs/2301.10377. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10377.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential Lemma and Coupled LLF Tail-Count Bound (Section 3.2, Case 1)

This module formalizes the Least-Laxity-First (LLF) deadline abstraction of Highest-Potential-First
(HPF), the **Potential Lemma** (Section 3.2, Case 1, lines 479–496 of `arXiv:2301.10377`), and the
coupled interleaving state-machine tail-count bound used to prove the sharp `(2x - 1) / (x - 1)`
competitive ratio of HPF in `ExpCompetitiveness.lean`.

## Main definitions

* `tokenHeight`, `IsLLF`, `expDeadline`: LLF deadline abstraction equivalent to HPF on exponential
  jobs for any `x > 1` and threshold `T > 0`.
* `lateCount`, `totalExcessLateness`: number of jobs missing real deadlines `d` and their total
  integer excess lateness.

## Main results

* `isHPF_iff_isLLF`: exact equivalence between `IsHPF x jobs S` and `IsLLF` with `expDeadline`.
* `potential_lemma`: at every timestep `t`, every active job in a valid HPF schedule has potential
  at most that of some active job in any valid schedule `S` (lines 479–496).
* `llf_all_on_time_of_valid`: if any valid schedule meets all deadlines `d` strictly, so does
  every valid LLF schedule.
* `llf_tail_count_le`: `lateCount d A ≤ lateCount d S + totalExcessLateness d S` for any valid
  LLF schedule `A` and any valid schedule `S`.
-/

public section

namespace Papers.arxiv_2301_10377

section LLFAndPotentialLemma

/-- Token height `h(i, w) = d i - p i + w` of job `i` after `w` units of work under real
deadline `d i`. Minimizing `tokenHeight` is equivalent to Least-Laxity-First (LLF) and to
maximizing `expPotential`. -/
def tokenHeight {ι : Type*} (d : ι → ℝ) (p : ι → ℕ) (i : ι) (w : ℕ) : ℝ :=
  d i - (p i : ℝ) + (w : ℝ)

/-- Evaluation of `tokenHeight`. -/
theorem tokenHeight_eq {ι : Type*} (d : ι → ℝ) (p : ι → ℕ) (i : ι) (w : ℕ) :
    tokenHeight d p i w = d i - (p i : ℝ) + (w : ℝ) := by
  rfl

/-- Least-Laxity-First (LLF) policy with real deadlines `d`: at every timestep `t`, if any job
is active, `S` processes an active job minimizing `tokenHeight d p i (workDone S i t)`. -/
def IsLLF {ι : Type*} (d : ι → ℝ) (r p : ι → ℕ) (S : Schedule ι) : Prop :=
  ∀ t : ℕ,
    (∃ i, IsActive r p S i t) →
    ∃ i, S t = some i ∧
      IsActive r p S i t ∧
      ∀ j, IsActive r p S j t →
        tokenHeight d p i (workDone S i t) ≤ tokenHeight d p j (workDone S j t)

/-- Characterization of `IsLLF`. -/
theorem isLLF_iff {ι : Type*} (d : ι → ℝ) (r p : ι → ℕ) (S : Schedule ι) :
    IsLLF d r p S ↔
      ∀ t : ℕ,
        (∃ i, IsActive r p S i t) →
        ∃ i, S t = some i ∧
          IsActive r p S i t ∧
          ∀ j, IsActive r p S j t →
            tokenHeight d p i (workDone S i t) ≤ tokenHeight d p j (workDone S j t) := by
  rfl

/-- Real deadline `d_i = r_i + log_x(T / s_i)` associated to an exponential job and threshold
`T > 0`. -/
noncomputable def expDeadline (x T : ℝ) (job : ExpJob) : ℝ :=
  (job.release : ℝ) + Real.logb x (T / job.startPenalty)

/-- Exact identity expressing `expPotential` in terms of `tokenHeight` and `expDeadline`. -/
theorem expPotential_eq_rpow_tokenHeight {ιE : Type*} {x T : ℝ} (hx : 1 < x) (hT : 0 < T)
    (jobs : ιE → ExpJob) (i : ιE) (w t : ℕ) :
    expPotential x (jobs i) w t =
      T * x ^ ((t : ℝ) - tokenHeight (fun j ↦ expDeadline x T (jobs j))
        (fun j ↦ (jobs j).procTime) i w) := by
  have hx0 : 0 < x := by linarith
  have hxne : x ≠ 1 := ne_of_gt hx
  have hs : 0 < (jobs i).startPenalty := (jobs i).startPenalty_pos
  have hdiv : 0 < T / (jobs i).startPenalty := div_pos hT hs
  rw [expPotential_eq, tokenHeight_eq]
  unfold expDeadline
  have hexp :
      (t : ℝ) - ((jobs i).release + Real.logb x (T / (jobs i).startPenalty) -
        ((jobs i).procTime : ℝ) + (w : ℝ)) =
      (((t : ℤ) - ((jobs i).release : ℤ) + (((jobs i).procTime : ℤ) - (w : ℤ)) : ℤ) : ℝ) +
        (-Real.logb x (T / (jobs i).startPenalty)) := by
    push_cast
    ring
  rw [hexp, Real.rpow_add hx0, Real.rpow_intCast, Real.rpow_neg (le_of_lt hx0),
    Real.rpow_logb hx0 hxne hdiv]
  field_simp [ne_of_gt hT, ne_of_gt hs]

/-- Exact identity `expJobPenalty x job c = T * x ^ (c - expDeadline x T job)`. -/
theorem expJobPenalty_eq_rpow_deadline {x T : ℝ} (hx : 1 < x) (hT : 0 < T)
    (job : ExpJob) (c : ℕ) :
    expJobPenalty x job c = T * x ^ ((c : ℝ) - expDeadline x T job) := by
  have hx0 : 0 < x := by linarith
  have hxne : x ≠ 1 := ne_of_gt hx
  have hs : 0 < job.startPenalty := job.startPenalty_pos
  have hdiv : 0 < T / job.startPenalty := div_pos hT hs
  rw [expJobPenalty_eq]
  unfold expDeadline
  have hexp : (c : ℝ) - ((job.release : ℝ) + Real.logb x (T / job.startPenalty)) =
      (((c : ℤ) - (job.release : ℤ) : ℤ) : ℝ) + (-Real.logb x (T / job.startPenalty)) := by
    push_cast
    ring
  rw [hexp, Real.rpow_add hx0, Real.rpow_intCast, Real.rpow_neg (le_of_lt hx0),
    Real.rpow_logb hx0 hxne hdiv]
  field_simp [ne_of_gt hT, ne_of_gt hs]

/-- For `x > 1` and `T > 0`, `expPotential` ordering is exact reverse of `tokenHeight` ordering. -/
theorem expPotential_le_iff_tokenHeight_le {ιE : Type*} {x T : ℝ} (hx : 1 < x) (hT : 0 < T)
    (jobs : ιE → ExpJob) (i j : ιE) (w₁ w₂ t : ℕ) :
    expPotential x (jobs i) w₁ t ≤ expPotential x (jobs j) w₂ t ↔
      tokenHeight (fun k ↦ expDeadline x T (jobs k)) (fun k ↦ (jobs k).procTime) j w₂ ≤
        tokenHeight (fun k ↦ expDeadline x T (jobs k)) (fun k ↦ (jobs k).procTime) i w₁ := by
  rw [expPotential_eq_rpow_tokenHeight hx hT jobs i w₁ t,
    expPotential_eq_rpow_tokenHeight hx hT jobs j w₂ t,
    mul_le_mul_iff_right₀ hT, Real.rpow_le_rpow_left_iff hx]
  constructor <;> intro h <;> linarith

/-- For `x > 1` and `T > 0`, `IsHPF x jobs S` is equivalent to `IsLLF` with `expDeadline x T`. -/
theorem isHPF_iff_isLLF {ιE : Type*} {x T : ℝ} (hx : 1 < x) (hT : 0 < T)
    (jobs : ιE → ExpJob) (S : Schedule ιE) :
    IsHPF x jobs S ↔
      IsLLF (fun k ↦ expDeadline x T (jobs k))
        (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) S := by
  rw [isHPF_iff, isLLF_iff]
  constructor
  · intro h t hact
    rcases h t hact with ⟨i, hSt, hiact, himax⟩
    refine ⟨i, hSt, hiact, fun j hj ↦ ?_⟩
    exact (expPotential_le_iff_tokenHeight_le hx hT jobs j i _ _ t).mp (himax j hj)
  · intro h t hact
    rcases h t hact with ⟨i, hSt, hiact, himin⟩
    refine ⟨i, hSt, hiact, fun j hj ↦ ?_⟩
    exact (expPotential_le_iff_tokenHeight_le hx hT jobs j i _ _ t).mpr (himin j hj)

/-- Core busy-interval lemma for LLF: if any job is active in a valid LLF schedule `A` at time `t`
with `tokenHeight ≤ h₀`, then any valid schedule `S` also has an active job at time `t` with
`tokenHeight ≤ h₀`. -/
theorem llf_exists_active_le_height {ι : Type*} [Finite ι]
    {d : ι → ℝ} {r p : ι → ℕ} {A S : Schedule ι}
    (hA_val : IsValidSchedule r p A) (hA_llf : IsLLF d r p A)
    (hS_val : IsValidSchedule r p S) (t : ℕ) (h₀ : ℝ)
    (hex : ∃ i, IsActive r p A i t ∧ tokenHeight d p i (workDone A i t) ≤ h₀) :
    ∃ j, IsActive r p S j t ∧ tokenHeight d p j (workDone S j t) ≤ h₀ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let q : ι → ℕ := fun j ↦ min (p j) (Int.toNat (⌊h₀ - d j + (p j : ℝ)⌋ + 1))
  have hq_iff : ∀ (j : ι) (w : ℕ),
      w < q j ↔ w < p j ∧ tokenHeight d p j w ≤ h₀ := by
    intro j w
    simp only [q, lt_min_iff, tokenHeight_eq]
    constructor
    · rintro ⟨hw_p, hw_q⟩
      refine ⟨hw_p, ?_⟩
      have h1 : (w : ℤ) < ⌊h₀ - d j + (p j : ℝ)⌋ + 1 := by
        by_cases hneg : ⌊h₀ - d j + (p j : ℝ)⌋ + 1 ≤ 0
        · have h0 : Int.toNat (⌊h₀ - d j + (p j : ℝ)⌋ + 1) = 0 := Int.toNat_of_nonpos hneg
          omega
        · push Not at hneg
          have hcast : ((Int.toNat (⌊h₀ - d j + (p j : ℝ)⌋ + 1) : ℕ) : ℤ) =
              ⌊h₀ - d j + (p j : ℝ)⌋ + 1 := Int.toNat_of_nonneg (le_of_lt hneg)
          omega
      have h2 : (w : ℤ) ≤ ⌊h₀ - d j + (p j : ℝ)⌋ := by omega
      have h3 : ((w : ℤ) : ℝ) ≤ h₀ - d j + (p j : ℝ) := Int.le_floor.mp h2
      push_cast at h3
      linarith
    · rintro ⟨hw_p, hle⟩
      refine ⟨hw_p, ?_⟩
      have h1 : ((w : ℤ) : ℝ) ≤ h₀ - d j + (p j : ℝ) := by push_cast; linarith
      have h2 : (w : ℤ) ≤ ⌊h₀ - d j + (p j : ℝ)⌋ := Int.le_floor.mpr h1
      have h3 : 0 ≤ ⌊h₀ - d j + (p j : ℝ)⌋ + 1 := by omega
      have hcast : ((Int.toNat (⌊h₀ - d j + (p j : ℝ)⌋ + 1) : ℕ) : ℤ) =
          ⌊h₀ - d j + (p j : ℝ)⌋ + 1 := Int.toNat_of_nonneg h3
      omega
  let Urgent : ℕ → Prop := fun τ ↦ ∃ j, r j ≤ τ ∧ workDone A j τ < q j
  have hex_u : ∃ u : ℕ, u ≤ t ∧ ∀ τ, u ≤ τ → τ < t → Urgent τ :=
    ⟨t, le_rfl, fun τ h1 h2 ↦ by omega⟩
  let uStar : ℕ := Nat.find hex_u
  have huStar_spec := Nat.find_spec hex_u
  have huStar_le : uStar ≤ t := huStar_spec.1
  have huStar_urg : ∀ τ, uStar ≤ τ → τ < t → Urgent τ := huStar_spec.2
  have hbefore : ∀ j, r j < uStar → q j ≤ workDone A j uStar := by
    intro j hrj
    have hu_pos : 0 < uStar := by omega
    have hnot_prev : ¬ (uStar - 1 ≤ t ∧ ∀ τ, uStar - 1 ≤ τ → τ < t → Urgent τ) :=
      Nat.find_min hex_u (by omega)
    have hnot_urg : ¬ Urgent (uStar - 1) := by
      intro hurg
      apply hnot_prev
      refine ⟨by omega, fun τ h1 h2 ↦ ?_⟩
      by_cases heq : τ = uStar - 1
      · rwa [heq]
      · exact huStar_urg τ (by omega) h2
    have hle_prev : q j ≤ workDone A j (uStar - 1) := by
      by_contra hlt
      push Not at hlt
      exact hnot_urg ⟨j, by omega, hlt⟩
    exact le_trans hle_prev (workDone_mono A j (by omega))
  let U : Finset ι := Finset.univ.filter (fun j ↦ uStar ≤ r j ∧ r j ≤ t)
  rcases (isValidSchedule_iff r p A).mp hA_val with ⟨_, _, hA_rel, _⟩
  rcases (isValidSchedule_iff r p S).mp hS_val with ⟨_, _, hS_rel, _⟩
  have hslot_U : ∀ τ, uStar ≤ τ → τ < t →
      ∃ a ∈ U, A τ = some a ∧ workDone A a τ < q a := by
    intro τ h1 h2
    rcases huStar_urg τ h1 h2 with ⟨j₀, hrj₀, hwj₀⟩
    have hj₀_act : IsActive r p A j₀ τ :=
      (isActive_iff r p A j₀ τ).mpr ⟨hrj₀, ((hq_iff j₀ _).mp hwj₀).1⟩
    rcases (isLLF_iff d r p A).mp hA_llf τ ⟨j₀, hj₀_act⟩ with ⟨a, hAa, ha_act, ha_min⟩
    have ha_h : tokenHeight d p a (workDone A a τ) ≤ h₀ :=
      le_trans (ha_min j₀ hj₀_act) ((hq_iff j₀ _).mp hwj₀).2
    have ha_act' := (isActive_iff r p A a τ).mp ha_act
    have ha_q : workDone A a τ < q a := (hq_iff a _).mpr ⟨ha_act'.2, ha_h⟩
    have hra_ge : uStar ≤ r a := by
      by_contra hlt
      push Not at hlt
      have hge := le_trans (hbefore a hlt) (workDone_mono A a h1)
      omega
    have ha_U : a ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hra_ge, by omega⟩
    exact ⟨a, ha_U, hAa, ha_q⟩
  have hA_le_q : ∀ τ, uStar ≤ τ → τ ≤ t → ∀ j ∈ U, workDone A j τ ≤ q j := by
    intro τ h1 h2
    induction τ, h1 using Nat.le_induction with
    | base =>
      intro j hj
      have hrj : uStar ≤ r j := (Finset.mem_filter.mp hj).2.1
      rw [workDone_eq_zero_of_le_release hA_rel j hrj]
      exact Nat.zero_le _
    | succ k hk ih =>
      intro j hj
      have hprev := ih (by omega) j hj
      by_cases hAk : A k = some j
      · rcases hslot_U k hk (by omega) with ⟨a, _, hAa, haq⟩
        rw [hAk] at hAa
        have hja : j = a := Option.some.inj hAa
        subst hja
        rw [workDone_succ_eq_self A hAk]
        omega
      · rw [workDone_succ_of_ne A hAk]
        exact hprev
  have hA_sum_eq : ∑ j ∈ U, workDone A j t = t - uStar := by
    have hstep : ∀ τ, uStar ≤ τ → τ ≤ t → ∑ j ∈ U, workDone A j τ = τ - uStar := by
      intro τ h1 h2
      induction τ, h1 using Nat.le_induction with
      | base =>
        rw [Nat.sub_self]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        exact workDone_eq_zero_of_le_release hA_rel j (Finset.mem_filter.mp hj).2.1
      | succ k hk ih =>
        have hprev := ih (by omega)
        rcases hslot_U k hk (by omega) with ⟨a, haU, hAk, _⟩
        have hsum_succ : ∑ j ∈ U, workDone A j (k + 1) =
            (∑ j ∈ U, workDone A j k) + 1 := by
          rw [← Finset.add_sum_erase _ _ haU, ← Finset.add_sum_erase _ _ haU]
          rw [workDone_succ_eq_self A hAk]
          have hrest : ∑ j ∈ U.erase a, workDone A j (k + 1) =
              ∑ j ∈ U.erase a, workDone A j k := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : j ≠ a := (Finset.mem_erase.mp hj).1
            have hAne : A k ≠ some j := by
              rw [hAk]
              exact fun h ↦ hne (Option.some.inj h).symm
            exact workDone_succ_of_ne A hAne
          rw [hrest]
          omega
        rw [hsum_succ, hprev]
        omega
    exact hstep t huStar_le le_rfl
  rcases hex with ⟨i₀, hi₀_act, hi₀_h⟩
  have hi₀_act' := (isActive_iff r p A i₀ t).mp hi₀_act
  have hi₀_q : workDone A i₀ t < q i₀ := (hq_iff i₀ _).mpr ⟨hi₀_act'.2, hi₀_h⟩
  have hi₀_ge : uStar ≤ r i₀ := by
    by_contra hlt
    push Not at hlt
    have hge := le_trans (hbefore i₀ hlt) (workDone_mono A i₀ huStar_le)
    omega
  have hi₀_U : i₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_ge, hi₀_act'.1⟩
  have hlt_q : t - uStar < ∑ j ∈ U, q j := by
    rw [← hA_sum_eq]
    exact Finset.sum_lt_sum (fun j hj ↦ hA_le_q t huStar_le le_rfl j hj) ⟨i₀, hi₀_U, hi₀_q⟩
  have hS_sum_le : ∑ j ∈ U, workDone S j t ≤ t - uStar := by
    have hzero : ∀ j ∈ U, workDone S j uStar = 0 := fun j hj ↦
      workDone_eq_zero_of_le_release hS_rel j (Finset.mem_filter.mp hj).2.1
    calc ∑ j ∈ U, workDone S j t
        = ∑ j ∈ U, (workDone S j t - workDone S j uStar) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [hzero j hj, Nat.sub_zero]
      _ ≤ t - uStar := sum_workDone_sub_le S U huStar_le
  have hS_lt : ∑ j ∈ U, workDone S j t < ∑ j ∈ U, q j := lt_of_le_of_lt hS_sum_le hlt_q
  have hex_S : ∃ j ∈ U, workDone S j t < q j := by
    by_contra hno
    push Not at hno
    have hge : ∑ j ∈ U, q j ≤ ∑ j ∈ U, workDone S j t := Finset.sum_le_sum hno
    omega
  rcases hex_S with ⟨j₀, hj₀_U, hj₀_q⟩
  have hj₀_rel : r j₀ ≤ t := (Finset.mem_filter.mp hj₀_U).2.2
  rcases (hq_iff j₀ _).mp hj₀_q with ⟨hj₀_p, hj₀_h⟩
  exact ⟨j₀, (isActive_iff r p S j₀ t).mpr ⟨hj₀_rel, hj₀_p⟩, hj₀_h⟩

/-- **Potential Lemma (Section 3.2, Case 1, lines 479–496)**:
For every `x > 1`, every finite exponential job instance, every valid HPF schedule `A`, every
valid schedule `S`, and every timestep `t`, if job `i` is active under `A` at time `t`, then
some job `j` is active under `S` at time `t` with at least as large a potential. -/
theorem potential_lemma {ιE : Type*} [Finite ιE] {x : ℝ} (hx : 1 < x)
    (jobs : ιE → ExpJob) {A S : Schedule ιE}
    (hA_val : IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) A)
    (hA_hpf : IsHPF x jobs A)
    (hS_val : IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) S)
    (t : ℕ) {i : ιE}
    (hi : IsActive (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) A i t) :
    ∃ j : ιE,
      IsActive (fun k ↦ (jobs k).release) (fun k ↦ (jobs k).procTime) S j t ∧
      expPotential x (jobs i) (workDone A i t) t ≤ expPotential x (jobs j) (workDone S j t) t := by
  have hA_llf := (isHPF_iff_isLLF hx zero_lt_one jobs A).mp hA_hpf
  let d : ιE → ℝ := fun k ↦ expDeadline x 1 (jobs k)
  let h₀ : ℝ := tokenHeight d (fun k ↦ (jobs k).procTime) i (workDone A i t)
  rcases llf_exists_active_le_height hA_val hA_llf hS_val t h₀ ⟨i, hi, le_rfl⟩ with
    ⟨j, hj_act, hj_h⟩
  exact ⟨j, hj_act, (expPotential_le_iff_tokenHeight_le hx zero_lt_one jobs i j _ _ t).mpr hj_h⟩

/-- Corollary of `llf_exists_active_le_height`: if a valid schedule `S` strictly meets all
deadlines `d`, then every valid LLF schedule `A` also strictly meets all deadlines `d`. -/
theorem llf_all_on_time_of_valid {ι : Type*} [Finite ι]
    {d : ι → ℝ} {r p : ι → ℕ} (hp : ∀ i, 0 < p i) {A S : Schedule ι}
    (hA_val : IsValidSchedule r p A) (hA_llf : IsLLF d r p A)
    (hS_val : IsValidSchedule r p S)
    (hS_ok : ∀ i, (completionTime S i : ℝ) < d i) :
    ∀ i, (completionTime A i : ℝ) < d i := by
  intro i
  by_contra hlate
  push Not at hlate
  have hcA_pos : 0 < completionTime A i := (completionTime_spec hA_val (hp i)).1
  let t : ℕ := completionTime A i - 1
  have ht_succ : t + 1 = completionTime A i := Nat.sub_add_cancel hcA_pos
  have hcomp := (completionTime_eq_succ_iff hA_val (hp i) t).mp ht_succ.symm
  have hi_rel : r i ≤ t := by
    rcases (isValidSchedule_iff r p A).mp hA_val with ⟨_, _, hA_rel, _⟩
    exact hA_rel t i hcomp.1
  have hi_act : IsActive r p A i t := (isActive_iff r p A i t).mpr ⟨hi_rel, by omega⟩
  have hi_h : tokenHeight d p i (workDone A i t) ≤ (t : ℝ) := by
    rw [tokenHeight_eq]
    have hw_cast : ((workDone A i t : ℝ) + 1) = (p i : ℝ) := by exact_mod_cast hcomp.2
    have hc_cast : ((t : ℝ) + 1) = (completionTime A i : ℝ) := by exact_mod_cast ht_succ
    linarith
  rcases llf_exists_active_le_height hA_val hA_llf hS_val t (t : ℝ) ⟨i, hi_act, hi_h⟩ with
    ⟨j, hj_act, hj_h⟩
  have hj_lt : t < completionTime S j :=
    (workDone_lt_procTime_iff hS_val (hp j) t).mp ((isActive_iff r p S j t).mp hj_act).2
  have hrem_le : p j - workDone S j t ≤ completionTime S j - t := by
    have hsub := sum_workDone_sub_le S {j} (le_of_lt hj_lt)
    rw [Finset.sum_singleton,
      workDone_eq_procTime_of_ge_completionTime hS_val (hp j) le_rfl] at hsub
    exact hsub
  have hle_work : workDone S j t ≤ p j := workDone_le_procTime hS_val j t
  have hrem_real : (p j : ℝ) - (workDone S j t : ℝ) ≤ (completionTime S j : ℝ) - (t : ℝ) := by
    have h1 : ((p j - workDone S j t : ℕ) : ℝ) ≤ ((completionTime S j - t : ℕ) : ℝ) := by
      exact_mod_cast hrem_le
    rw [Nat.cast_sub hle_work, Nat.cast_sub (le_of_lt hj_lt)] at h1
    exact h1
  rw [tokenHeight_eq] at hj_h
  have hS_j := hS_ok j
  linarith

end LLFAndPotentialLemma

section CoupledInterleaving

/-- Number of jobs `i` with `d i ≤ completionTime S i`. -/
noncomputable def lateCount {ι : Type*} [Fintype ι] (d : ι → ℝ) (S : Schedule ι) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i ↦ d i ≤ (completionTime S i : ℝ))).card

/-- Total integer excess lateness `∑_{i : d i ≤ c_i^S} (c_i^S - ⌈d i⌉ + 1)`. -/
noncomputable def totalExcessLateness {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (S : Schedule ι) : ℕ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i ↦ d i ≤ (completionTime S i : ℝ)),
    Int.toNat ((completionTime S i : ℤ) - ⌈d i⌉ + 1)

/-- Characterization of `lateCount` via any finset equal to `{i | d i ≤ completionTime S i}`. -/
theorem lateCount_eq_card_of_mem_iff {ι : Type*} [Fintype ι] (d : ι → ℝ) (S : Schedule ι)
    (A : Finset ι) (h : ∀ i, i ∈ A ↔ d i ≤ (completionTime S i : ℝ)) :
    lateCount d S = A.card := by
  classical
  unfold lateCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]

/-- Characterization of `totalExcessLateness`. -/
theorem totalExcessLateness_eq_sum {ι : Type*} [Fintype ι] (d : ι → ℝ) (S : Schedule ι) :
    totalExcessLateness d S =
      ∑ i : ι, by
        classical
        exact if d i ≤ (completionTime S i : ℝ)
          then Int.toNat ((completionTime S i : ℤ) - ⌈d i⌉ + 1) else 0 := by
  classical
  unfold totalExcessLateness
  rw [Finset.sum_filter]

/-- Choice of a small positive shift `ε ∈ (0, 1)` strictly below `bound` and strictly below the
positive fractional part of `d i` for every `i ≠ jStar`. -/
private lemma exists_good_eps {ι : Type*} [Finite ι] (d : ι → ℝ) (jStar : ι)
    {bound : ℝ} (hbound : 0 < bound) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε < bound ∧
      ∀ i, i ≠ jStar → ∀ k : ℤ, (k : ℝ) < d i → (k : ℝ) + ε < d i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let posFracs : Finset ℝ :=
    (Finset.univ.filter (fun i : ι ↦ i ≠ jStar ∧ (⌊d i⌋ : ℝ) < d i)).image
      (fun i ↦ d i - (⌊d i⌋ : ℝ))
  let cands : Finset ℝ := insert 1 (insert bound posFracs)
  have hcands_ne : cands.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let m : ℝ := cands.min' hcands_ne
  have hm_pos : 0 < m := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy1
    · exact zero_lt_one
    · rcases Finset.mem_insert.mp hy1 with rfl | hy2
      · exact hbound
      · rcases Finset.mem_image.mp hy2 with ⟨i, hi, rfl⟩
        have hlt := (Finset.mem_filter.mp hi).2.2
        linarith
  refine ⟨m / 2, by linarith, ?_, ?_, ?_⟩
  · have hm1 : m ≤ 1 := Finset.min'_le cands 1 (Finset.mem_insert_self 1 _)
    linarith
  · have hmb : m ≤ bound := Finset.min'_le cands bound
      (Finset.mem_insert_of_mem (Finset.mem_insert_self bound _))
    linarith
  · intro i hi k hk
    by_cases hlt : (⌊d i⌋ : ℝ) < d i
    · have hmem : d i - (⌊d i⌋ : ℝ) ∈ posFracs :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, hlt⟩, rfl⟩
      have hm_le : m ≤ d i - (⌊d i⌋ : ℝ) :=
        Finset.min'_le cands _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem))
      have hk_le : k ≤ ⌊d i⌋ := Int.le_floor.mpr (le_of_lt hk)
      have hk_real : (k : ℝ) ≤ (⌊d i⌋ : ℝ) := by exact_mod_cast hk_le
      linarith
    · push Not at hlt
      have heq : (⌊d i⌋ : ℝ) = d i := le_antisymm (Int.floor_le (d i)) hlt
      have hk_lt : k < ⌊d i⌋ := by
        have : (k : ℝ) < (⌊d i⌋ : ℝ) := by linarith
        exact_mod_cast this
      have hk_le : (k : ℝ) + 1 ≤ (⌊d i⌋ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk_lt
      have hm1 : m ≤ 1 := Finset.min'_le cands 1 (Finset.mem_insert_self 1 _)
      linarith

/-- State-machine invariant coupling `A₁` (LLF for `dA = update d jStar d₁`) and `A₂` (LLF for
`dB = update d jStar d₂`). -/
private def CouplingInv {ι : Type*} [DecidableEq ι] (d : ι → ℝ) (p : ι → ℕ) (jStar : ι)
    (d₁ d₂ : ℝ) (w₁ w₂ : ι → ℕ) : Prop :=
  (∀ i, w₂ i = w₁ i) ∨
  (w₁ jStar = w₂ jStar + 1 ∧
    ∃ z : ι, z ≠ jStar ∧
      w₂ z = w₁ z + 1 ∧
      (∀ i, i ≠ jStar → i ≠ z → w₂ i = w₁ i) ∧
      tokenHeight (Function.update d jStar d₁) p jStar (w₂ jStar) ≤
        tokenHeight (Function.update d jStar d₁) p z (w₁ z) ∧
      tokenHeight (Function.update d jStar d₁) p z (w₁ z) <
        tokenHeight (Function.update d jStar d₂) p jStar (w₂ jStar))

/-- Single coupled transition step constructing `A₂ t` and `w₂(t + 1)` from `A₁ t` and `w₂(t)`. -/
private noncomputable def coupledStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (r p : ι → ℕ) (jStar : ι) (d₂ : ℝ)
    (A₁ : Schedule ι) (t : ℕ) (w₂ : ι → ℕ) : Option ι × (ι → ℕ) := by
  classical
  let dB := Function.update d jStar d₂
  let act₂ : Finset ι := Finset.univ.filter (fun i ↦ r i ≤ t ∧ w₂ i < p i)
  exact if h : act₂.Nonempty then
    let minH := (Finset.exists_min_image act₂ (fun i ↦ tokenHeight dB p i (w₂ i)) h).choose
    let minVal := tokenHeight dB p minH (w₂ minH)
    let chosen : ι :=
      match A₁ t with
      | some a =>
        if a ∈ act₂ ∧ tokenHeight dB p a (w₂ a) ≤ minVal then a
        else minH
      | none => minH
    (some chosen, Function.update w₂ chosen (w₂ chosen + 1))
  else
    (none, w₂)

private noncomputable def coupledWork {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (r p : ι → ℕ) (jStar : ι) (d₂ : ℝ) (A₁ : Schedule ι) : ℕ → (ι → ℕ)
  | 0 => fun _ ↦ 0
  | t + 1 => (coupledStep d r p jStar d₂ A₁ t (coupledWork d r p jStar d₂ A₁ t)).2

private noncomputable def coupledSchedule {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (r p : ι → ℕ) (jStar : ι) (d₂ : ℝ) (A₁ : Schedule ι) : Schedule ι :=
  fun t ↦ (coupledStep d r p jStar d₂ A₁ t (coupledWork d r p jStar d₂ A₁ t)).1

/-- Clean step specification for `coupledStep`. -/
private lemma coupledStep_spec' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (r p : ι → ℕ) (jStar : ι) (d₂ : ℝ) (A₁ : Schedule ι) (t : ℕ) (w₂ : ι → ℕ) :
    let dB := Function.update d jStar d₂
    let res := coupledStep d r p jStar d₂ A₁ t w₂
    ((∃ i, r i ≤ t ∧ w₂ i < p i) →
      ∃ c, res.1 = some c ∧ r c ≤ t ∧ w₂ c < p c ∧
        (∀ i, r i ≤ t ∧ w₂ i < p i →
          tokenHeight dB p c (w₂ c) ≤ tokenHeight dB p i (w₂ i)) ∧
        res.2 c = w₂ c + 1 ∧
        (∀ i, i ≠ c → res.2 i = w₂ i) ∧
        (∀ a, A₁ t = some a → r a ≤ t → w₂ a < p a →
          (∀ i, r i ≤ t ∧ w₂ i < p i →
            tokenHeight dB p a (w₂ a) ≤ tokenHeight dB p i (w₂ i)) → c = a)) ∧
    ((¬ ∃ i, r i ≤ t ∧ w₂ i < p i) → res.1 = none ∧ res.2 = w₂) := by
  classical
  intro dB res
  unfold res coupledStep
  dsimp only
  let act₂ : Finset ι := Finset.univ.filter (fun i ↦ r i ≤ t ∧ w₂ i < p i)
  constructor
  · intro ⟨i₀, hi₀⟩
    have hne : act₂.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    set minH := (Finset.exists_min_image act₂ (fun i ↦ tokenHeight dB p i (w₂ i)) hne).choose
    have hmin_spec :=
      (Finset.exists_min_image act₂ (fun i ↦ tokenHeight dB p i (w₂ i)) hne).choose_spec
    have hmin_mem : minH ∈ act₂ := hmin_spec.1
    have hmin_le : ∀ i ∈ act₂,
        tokenHeight dB p minH (w₂ minH) ≤ tokenHeight dB p i (w₂ i) := hmin_spec.2
    set chosen : ι :=
      match A₁ t with
      | some a =>
        if a ∈ act₂ ∧ tokenHeight dB p a (w₂ a) ≤ tokenHeight dB p minH (w₂ minH) then a
        else minH
      | none => minH
    have hchosen_mem : chosen ∈ act₂ := by
      dsimp only [chosen]
      cases A₁ t with
      | none => exact hmin_mem
      | some a =>
        by_cases h1 : a ∈ act₂ ∧ tokenHeight dB p a (w₂ a) ≤ tokenHeight dB p minH (w₂ minH)
        · simp [h1]
        · simp [h1, hmin_mem]
    have hchosen_le : tokenHeight dB p chosen (w₂ chosen) ≤
        tokenHeight dB p minH (w₂ minH) := by
      dsimp only [chosen]
      cases A₁ t with
      | none => exact le_rfl
      | some a =>
        by_cases h1 : a ∈ act₂ ∧ tokenHeight dB p a (w₂ a) ≤ tokenHeight dB p minH (w₂ minH)
        · simp [h1]
        · simp [h1]
    have hact_c := (Finset.mem_filter.mp hchosen_mem).2
    refine ⟨chosen, rfl, hact_c.1, hact_c.2, ?_, Function.update_self _ _ _,
      fun i hi ↦ Function.update_of_ne hi _ _, ?_⟩
    · intro i hi
      exact le_trans hchosen_le (hmin_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
    · intro a hAa hra hwa ha_min
      dsimp only [chosen]
      rw [hAa]
      have ha_mem : a ∈ act₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hra, hwa⟩
      have ha_le : tokenHeight dB p a (w₂ a) ≤ tokenHeight dB p minH (w₂ minH) :=
        ha_min minH (Finset.mem_filter.mp hmin_mem).2
      simp [ha_mem, ha_le]
  · intro hno
    have hnot : ¬ act₂.Nonempty := by
      rintro ⟨i, hi⟩
      exact hno ⟨i, (Finset.mem_filter.mp hi).2⟩
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
    exact ⟨rfl, rfl⟩

private lemma workDone_coupledSchedule_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (r p : ι → ℕ) (jStar : ι) (d₂ : ℝ) (A₁ : Schedule ι) :
    ∀ t i, workDone (coupledSchedule d r p jStar d₂ A₁) i t =
      coupledWork d r p jStar d₂ A₁ t i := by
  intro t
  induction t with
  | zero =>
    intro i
    simp [coupledWork]
  | succ k ih =>
    intro i
    change workDone (coupledSchedule d r p jStar d₂ A₁) i (k + 1) =
      (coupledStep d r p jStar d₂ A₁ k (coupledWork d r p jStar d₂ A₁ k)).2 i
    by_cases hact : ∃ j, r j ≤ k ∧ coupledWork d r p jStar d₂ A₁ k j < p j
    · rcases (coupledStep_spec' d r p jStar d₂ A₁ k _).1 hact with
        ⟨c, h1, _, _, _, h2c, h2ne, _⟩
      have hSk : coupledSchedule d r p jStar d₂ A₁ k = some c := h1
      by_cases hi : i = c
      · subst i
        rw [workDone_succ_eq_self _ hSk, ih c, h2c]
      · have hne : coupledSchedule d r p jStar d₂ A₁ k ≠ some i := by
          rw [hSk]; exact fun h ↦ hi (Option.some.inj h).symm
        rw [workDone_succ_of_ne _ hne, ih i, h2ne i hi]
    · rcases (coupledStep_spec' d r p jStar d₂ A₁ k _).2 hact with ⟨h1, h2⟩
      have hSk : coupledSchedule d r p jStar d₂ A₁ k = none := h1
      have hne : coupledSchedule d r p jStar d₂ A₁ k ≠ some i := by rw [hSk]; simp
      rw [workDone_succ_of_ne _ hne, ih i, h2]

/-- Single-step interleaving theorem: increasing one job's deadline from `d₁` to `d₂ = M + ε`
with `d₁ < d₂ ≤ d₁ + 1` and `ε` avoiding other jobs' positive fractional parts creates a valid
LLF schedule `A₂` with at most one fewer late job outside `{jStar}`. -/
private lemma llf_step_late_count_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (r p : ι → ℕ) (hp : ∀ i, 0 < p i) (jStar : ι)
    {d₁ d₂ : ℝ} {M : ℤ} {ε : ℝ}
    (h12_lt : d₁ < d₂) (h12_le : d₂ ≤ d₁ + 1) (hd₂ : d₂ = (M : ℝ) + ε)
    (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hε_avoid : ∀ i, i ≠ jStar → ∀ k : ℤ, (k : ℝ) < d i → (k : ℝ) + ε < d i)
    {A₁ : Schedule ι}
    (hA₁_val : IsValidSchedule r p A₁)
    (hA₁_llf : IsLLF (Function.update d jStar d₁) r p A₁) :
    ∃ A₂ : Schedule ι,
      IsValidSchedule r p A₂ ∧
      IsLLF (Function.update d jStar d₂) r p A₂ ∧
      (by classical exact
        (Finset.univ.filter (fun i ↦ i ≠ jStar ∧ d i ≤ (completionTime A₁ i : ℝ))).card) ≤
      (by classical exact
        (Finset.univ.filter (fun i ↦ i ≠ jStar ∧ d i ≤ (completionTime A₂ i : ℝ))).card) + 1 := by
  classical
  let dA := Function.update d jStar d₁
  let dB := Function.update d jStar d₂
  let A₂ := coupledSchedule d r p jStar d₂ A₁
  have hB_eq_A : ∀ i, i ≠ jStar → ∀ w, tokenHeight dB p i w = tokenHeight dA p i w := by
    intro i hi w
    simp [tokenHeight, dA, dB, Function.update_of_ne hi]
  have hA_eq_d : ∀ i, i ≠ jStar → ∀ w, tokenHeight dA p i w = d i - (p i : ℝ) + (w : ℝ) := by
    intro i hi w
    simp [tokenHeight, dA, Function.update_of_ne hi]
  have hB_jStar : ∀ w, tokenHeight dB p jStar w = d₂ - (p jStar : ℝ) + (w : ℝ) := by
    intro w
    simp [tokenHeight, dB]
  have hA_jStar : ∀ w, tokenHeight dA p jStar w = d₁ - (p jStar : ℝ) + (w : ℝ) := by
    intro w
    simp [tokenHeight, dA]
  have hno_tie : ∀ i, i ≠ jStar → ∀ w₁ w₂, tokenHeight dB p i w₁ ≠ tokenHeight dB p jStar w₂ := by
    intro i hi w₁ w₂ heq
    rw [hB_eq_A i hi, hA_eq_d i hi, hB_jStar, hd₂] at heq
    let k : ℤ := M - (p jStar : ℤ) + (w₂ : ℤ) + (p i : ℤ) - (w₁ : ℤ)
    have hdi : d i = (k : ℝ) + ε := by
      dsimp only [k]
      push_cast
      linarith
    have hlt : (k : ℝ) < d i := by linarith
    have hbad := hε_avoid i hi k hlt
    linarith
  have hA₂_rel : ∀ t i, A₂ t = some i → r i ≤ t := by
    intro t i hAt
    by_cases hact : ∃ j, r j ≤ t ∧ coupledWork d r p jStar d₂ A₁ t j < p j
    · rcases (coupledStep_spec' d r p jStar d₂ A₁ t _).1 hact with ⟨c, h1, hrc, _, _, _, _, _⟩
      change (coupledStep d r p jStar d₂ A₁ t (coupledWork d r p jStar d₂ A₁ t)).1 = some i at hAt
      rw [h1] at hAt
      have hic : i = c := (Option.some.inj hAt).symm
      subst hic
      exact hrc
    · have hnone := ((coupledStep_spec' d r p jStar d₂ A₁ t _).2 hact).1
      change (coupledStep d r p jStar d₂ A₁ t (coupledWork d r p jStar d₂ A₁ t)).1 = some i at hAt
      rw [hnone] at hAt
      simp at hAt
  have hA₂_wle : ∀ t i, workDone A₂ i t ≤ p i := by
    intro t
    induction t with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      by_cases hAk : A₂ k = some i
      · rw [workDone_succ_eq_self A₂ hAk]
        by_cases hact : ∃ j, r j ≤ k ∧ coupledWork d r p jStar d₂ A₁ k j < p j
        · rcases (coupledStep_spec' d r p jStar d₂ A₁ k _).1 hact with
            ⟨c, h1, _, hwc, _, _, _, _⟩
          change (coupledStep d r p jStar d₂ A₁ k _).1 = some i at hAk
          rw [h1] at hAk
          have hic : i = c := (Option.some.inj hAk).symm
          subst hic
          rw [workDone_coupledSchedule_eq]
          exact hwc
        · have hnone := ((coupledStep_spec' d r p jStar d₂ A₁ k _).2 hact).1
          change (coupledStep d r p jStar d₂ A₁ k _).1 = some i at hAk
          rw [hnone] at hAk
          simp at hAk
      · rw [workDone_succ_of_ne A₂ hAk]
        exact ih i
  have hA₂_llf : IsLLF dB r p A₂ := by
    rw [isLLF_iff]
    intro t ⟨i₀, hi₀⟩
    have hi₀' := (isActive_iff r p A₂ i₀ t).mp hi₀
    rw [workDone_coupledSchedule_eq] at hi₀'
    rcases (coupledStep_spec' d r p jStar d₂ A₁ t _).1 ⟨i₀, hi₀'⟩ with
      ⟨c, h1, hrc, hwc, hmin, _, _, _⟩
    refine ⟨c, h1, (isActive_iff r p A₂ c t).mpr ⟨hrc, ?_⟩, fun j hj ↦ ?_⟩
    · rwa [workDone_coupledSchedule_eq]
    · have hj' := (isActive_iff r p A₂ j t).mp hj
      rw [workDone_coupledSchedule_eq] at hj'
      rw [workDone_coupledSchedule_eq, workDone_coupledSchedule_eq]
      exact hmin j hj'
  rcases (isValidSchedule_iff r p A₁).mp hA₁_val with ⟨H, hA₁_idle, hA₁_rel, hA₁_done⟩
  have hinv : ∀ t, CouplingInv d p jStar d₁ d₂
      (fun i ↦ workDone A₁ i t) (fun i ↦ workDone A₂ i t) := by
    intro t
    induction t with
    | zero =>
      exact Or.inl fun i ↦ by simp
    | succ k ih =>
      rcases ih with h0 | ⟨hw1j, z, hz_ne, hw2z, hother, hlow, hhigh⟩
      · -- State 0 at time k
        dsimp only at h0
        by_cases hact1 : ∃ i, IsActive r p A₁ i k
        · rcases (isLLF_iff dA r p A₁).mp hA₁_llf k hact1 with ⟨a, hA₁k, ha_act, ha_min⟩
          have ha_act' := (isActive_iff r p A₁ a k).mp ha_act
          have hact2 : ∃ i, r i ≤ k ∧ coupledWork d r p jStar d₂ A₁ k i < p i :=
            ⟨a, ha_act'.1, by rw [← workDone_coupledSchedule_eq, h0 a]; exact ha_act'.2⟩
          rcases (coupledStep_spec' d r p jStar d₂ A₁ k _).1 hact2 with
            ⟨c, hA₂k, hrc, hwc, hc_min, _, _, hpick_a⟩
          have hA₂k' : A₂ k = some c := hA₂k
          have hc_act1 : IsActive r p A₁ c k :=
            (isActive_iff r p A₁ c k).mpr
              ⟨hrc, by rw [← h0 c, workDone_coupledSchedule_eq]; exact hwc⟩
          by_cases ha_j : a = jStar
          · subst a
            by_cases hc_j : c = jStar
            · subst c
              left
              intro i
              dsimp only
              by_cases hi : i = jStar
              · subst hi
                rw [workDone_succ_eq_self A₂ hA₂k', workDone_succ_eq_self A₁ hA₁k, h0]
              · have hne1 : A₁ k ≠ some i := by rw [hA₁k]; simp [Ne.symm hi]
                have hne2 : A₂ k ≠ some i := by rw [hA₂k']; simp [Ne.symm hi]
                rw [workDone_succ_of_ne A₂ hne2, workDone_succ_of_ne A₁ hne1, h0]
            · -- Transition State 0 -> State 1 with z = c
              right
              have hne1_c : A₁ k ≠ some c := by rw [hA₁k]; simp [Ne.symm hc_j]
              have hne2_j : A₂ k ≠ some jStar := by rw [hA₂k']; simp [hc_j]
              have hlt_cj : tokenHeight dB p c (workDone A₂ c k) <
                  tokenHeight dB p jStar (workDone A₂ jStar k) := by
                have hle := hc_min jStar ⟨ha_act'.1,
                  by rw [← workDone_coupledSchedule_eq, h0]; exact ha_act'.2⟩
                rw [← workDone_coupledSchedule_eq, ← workDone_coupledSchedule_eq] at hle
                exact lt_of_le_of_ne hle (hno_tie c hc_j _ _)
              refine ⟨?_, c, hc_j, ?_, ?_, ?_, ?_⟩
              · dsimp only
                rw [workDone_succ_eq_self A₁ hA₁k, workDone_succ_of_ne A₂ hne2_j, h0]
              · dsimp only
                rw [workDone_succ_eq_self A₂ hA₂k', workDone_succ_of_ne A₁ hne1_c, h0]
              · intro i hij hic
                dsimp only
                have hne1 : A₁ k ≠ some i := by rw [hA₁k]; simp [Ne.symm hij]
                have hne2 : A₂ k ≠ some i := by rw [hA₂k']; simp [Ne.symm hic]
                rw [workDone_succ_of_ne A₂ hne2, workDone_succ_of_ne A₁ hne1, h0]
              · dsimp only
                rw [workDone_succ_of_ne A₂ hne2_j, workDone_succ_of_ne A₁ hne1_c, h0]
                exact ha_min c hc_act1
              · dsimp only
                rw [workDone_succ_of_ne A₁ hne1_c, workDone_succ_of_ne A₂ hne2_j,
                  ← hB_eq_A c hc_j, ← h0 c]
                exact hlt_cj
          · -- a ≠ jStar: a still minimizes dB, so c = a and stay State 0
            have hc_eq_a : c = a := by
              refine hpick_a a hA₁k ha_act'.1
                (by rw [← workDone_coupledSchedule_eq, h0]; exact ha_act'.2) fun i hi ↦ ?_
              rw [← workDone_coupledSchedule_eq, ← workDone_coupledSchedule_eq, h0 a, h0 i]
              have hi_act1 : IsActive r p A₁ i k :=
                (isActive_iff r p A₁ i k).mpr
                  ⟨hi.1, by rw [← h0 i, workDone_coupledSchedule_eq]; exact hi.2⟩
              have hleA := ha_min i hi_act1
              rw [hB_eq_A a ha_j]
              by_cases hij : i = jStar
              · subst i
                rw [hA_jStar] at hleA
                rw [hB_jStar]
                linarith
              · rw [hB_eq_A i hij]
                exact hleA
            subst c
            left
            intro i
            dsimp only
            by_cases hi : i = a
            · subst hi
              rw [workDone_succ_eq_self A₂ hA₂k', workDone_succ_eq_self A₁ hA₁k, h0]
            · have hne1 : A₁ k ≠ some i := by rw [hA₁k]; simp [Ne.symm hi]
              have hne2 : A₂ k ≠ some i := by rw [hA₂k']; simp [Ne.symm hi]
              rw [workDone_succ_of_ne A₂ hne2, workDone_succ_of_ne A₁ hne1, h0]
        · -- No job active in A₁ (hence none in A₂)
          have hA₁k : A₁ k = none := by
            cases h : A₁ k with
            | none => rfl
            | some i =>
              exfalso
              apply hact1
              refine ⟨i, (isActive_iff r p A₁ i k).mpr ⟨hA₁_rel k i h, ?_⟩⟩
              have hle := workDone_le_procTime hA₁_val i (k + 1)
              rw [workDone_succ_eq_self A₁ h] at hle
              omega
          have hno2 : ¬ ∃ i, r i ≤ k ∧ coupledWork d r p jStar d₂ A₁ k i < p i := by
            rintro ⟨i, hri, hwi⟩
            rw [← workDone_coupledSchedule_eq, h0 i] at hwi
            exact hact1 ⟨i, (isActive_iff r p A₁ i k).mpr ⟨hri, hwi⟩⟩
          have hA₂k : A₂ k = none := ((coupledStep_spec' d r p jStar d₂ A₁ k _).2 hno2).1
          left
          intro i
          dsimp only
          rw [workDone_succ_of_ne A₂ (by rw [hA₂k]; simp),
            workDone_succ_of_ne A₁ (by rw [hA₁k]; simp), h0]
      · -- State 1 at time k with offset job z ≠ jStar
        dsimp only at hw1j hw2z hother hlow hhigh
        have hz_rel : r z ≤ k := by
          by_contra hlt
          push Not at hlt
          have h0z := workDone_eq_zero_of_le_release hA₂_rel z (le_of_lt hlt)
          omega
        have hz_act1 : IsActive r p A₁ z k :=
          (isActive_iff r p A₁ z k).mpr ⟨hz_rel, by have := hA₂_wle k z; omega⟩
        have hj_rel : r jStar ≤ k := by
          by_contra hlt
          push Not at hlt
          have h0j := workDone_eq_zero_of_le_release hA₁_rel jStar (le_of_lt hlt)
          omega
        have hj_act2 : r jStar ≤ k ∧ workDone A₂ jStar k < p jStar :=
          ⟨hj_rel, by have := workDone_le_procTime hA₁_val jStar k; omega⟩
        rcases (isLLF_iff dA r p A₁).mp hA₁_llf k ⟨z, hz_act1⟩ with ⟨a, hA₁k, ha_act, ha_min⟩
        have ha_act' := (isActive_iff r p A₁ a k).mp ha_act
        have ha_ne_j : a ≠ jStar := by
          intro heq
          subst a
          have hle := ha_min z hz_act1
          rw [hA_jStar, hw1j] at hle
          rw [hB_jStar] at hhigh
          push_cast at hle
          linarith
        have hact2 : ∃ i, r i ≤ k ∧ coupledWork d r p jStar d₂ A₁ k i < p i :=
          ⟨jStar, hj_act2.1, by rw [← workDone_coupledSchedule_eq]; exact hj_act2.2⟩
        rcases (coupledStep_spec' d r p jStar d₂ A₁ k _).1 hact2 with
          ⟨c, hA₂k, hrc, hwc, hc_min, _, _, hpick_a⟩
        have hA₂k' : A₂ k = some c := hA₂k
        by_cases ha_z : a = z
        · subst a
          by_cases hc_j : c = jStar
          · -- Transition State 1 -> State 0!
            subst c
            left
            intro i
            dsimp only
            by_cases hi1 : i = jStar
            · subst i
              have hne1 : A₁ k ≠ some jStar := by rw [hA₁k]; simp [hz_ne]
              rw [workDone_succ_eq_self A₂ hA₂k', workDone_succ_of_ne A₁ hne1, hw1j]
            · by_cases hi2 : i = z
              · subst i
                have hne2 : A₂ k ≠ some z := by rw [hA₂k']; simp [Ne.symm hz_ne]
                rw [workDone_succ_of_ne A₂ hne2, workDone_succ_eq_self A₁ hA₁k, hw2z]
              · have hne1 : A₁ k ≠ some i := by rw [hA₁k]; simp [Ne.symm hi2]
                have hne2 : A₂ k ≠ some i := by rw [hA₂k']; simp [Ne.symm hi1]
                rw [workDone_succ_of_ne A₂ hne2, workDone_succ_of_ne A₁ hne1, hother i hi1 hi2]
          · -- Stay in State 1 with new offset job c ≠ jStar
            right
            have hne1_j : A₁ k ≠ some jStar := by rw [hA₁k]; simp [hz_ne]
            have hne2_j : A₂ k ≠ some jStar := by rw [hA₂k']; simp [hc_j]
            have hlt_cj : tokenHeight dB p c (workDone A₂ c k) <
                tokenHeight dB p jStar (workDone A₂ jStar k) := by
              have hle := hc_min jStar ⟨hj_act2.1,
                by rw [← workDone_coupledSchedule_eq]; exact hj_act2.2⟩
              rw [← workDone_coupledSchedule_eq, ← workDone_coupledSchedule_eq] at hle
              exact lt_of_le_of_ne hle (hno_tie c hc_j _ _)
            by_cases hc_z : c = z
            · subst c
              refine ⟨?_, z, hz_ne, ?_, ?_, ?_, ?_⟩
              · dsimp only
                rw [workDone_succ_of_ne A₁ hne1_j, workDone_succ_of_ne A₂ hne2_j, hw1j]
              · dsimp only
                rw [workDone_succ_eq_self A₂ hA₂k', workDone_succ_eq_self A₁ hA₁k, hw2z]
              · intro i hij hiz
                dsimp only
                have hne1 : A₁ k ≠ some i := by rw [hA₁k]; simp [Ne.symm hiz]
                have hne2 : A₂ k ≠ some i := by rw [hA₂k']; simp [Ne.symm hiz]
                rw [workDone_succ_of_ne A₂ hne2, workDone_succ_of_ne A₁ hne1, hother i hij hiz]
              · dsimp only
                rw [workDone_succ_of_ne A₂ hne2_j, workDone_succ_eq_self A₁ hA₁k]
                have hinc : tokenHeight dA p z (workDone A₁ z k) ≤
                    tokenHeight dA p z (workDone A₁ z k + 1) := by
                  simp only [tokenHeight]; push_cast; linarith
                exact le_trans hlow hinc
              · dsimp only
                rw [workDone_succ_eq_self A₁ hA₁k, workDone_succ_of_ne A₂ hne2_j,
                  ← hw2z, ← hB_eq_A z hz_ne]
                exact hlt_cj
            · -- c ≠ z and c ≠ jStar
              have hne1_c : A₁ k ≠ some c := by rw [hA₁k]; simp [Ne.symm hc_z]
              have hne2_z : A₂ k ≠ some z := by rw [hA₂k']; simp [hc_z]
              have hwc_eq : workDone A₂ c k = workDone A₁ c k := hother c hc_j hc_z
              have hc_act1 : IsActive r p A₁ c k :=
                (isActive_iff r p A₁ c k).mpr
                  ⟨hrc, by rw [← hwc_eq, workDone_coupledSchedule_eq]; exact hwc⟩
              refine ⟨?_, c, hc_j, ?_, ?_, ?_, ?_⟩
              · dsimp only
                rw [workDone_succ_of_ne A₁ hne1_j, workDone_succ_of_ne A₂ hne2_j, hw1j]
              · dsimp only
                rw [workDone_succ_eq_self A₂ hA₂k', workDone_succ_of_ne A₁ hne1_c, hwc_eq]
              · intro i hij hic
                dsimp only
                by_cases hiz : i = z
                · subst i
                  rw [workDone_succ_of_ne A₂ hne2_z, workDone_succ_eq_self A₁ hA₁k, hw2z]
                · have hne1 : A₁ k ≠ some i := by rw [hA₁k]; simp [Ne.symm hiz]
                  have hne2 : A₂ k ≠ some i := by rw [hA₂k']; simp [Ne.symm hic]
                  rw [workDone_succ_of_ne A₂ hne2, workDone_succ_of_ne A₁ hne1, hother i hij hiz]
              · dsimp only
                rw [workDone_succ_of_ne A₂ hne2_j, workDone_succ_of_ne A₁ hne1_c]
                exact le_trans hlow (ha_min c hc_act1)
              · dsimp only
                rw [workDone_succ_of_ne A₁ hne1_c, workDone_succ_of_ne A₂ hne2_j,
                  ← hwc_eq, ← hB_eq_A c hc_j]
                exact hlt_cj
        · -- a ≠ z and a ≠ jStar: a minimizes dB over Act₂(k), so c = a and stay State 1 with z
          have hwa_eq : workDone A₂ a k = workDone A₁ a k := hother a ha_ne_j ha_z
          have ha_le_z : tokenHeight dA p a (workDone A₁ a k) ≤
              tokenHeight dA p z (workDone A₁ z k) := ha_min z hz_act1
          have hc_eq_a : c = a := by
            refine hpick_a a hA₁k ha_act'.1
              (by rw [← workDone_coupledSchedule_eq, hwa_eq]; exact ha_act'.2) fun i hi ↦ ?_
            rw [← workDone_coupledSchedule_eq, ← workDone_coupledSchedule_eq, hwa_eq,
              hB_eq_A a ha_ne_j]
            by_cases hi1 : i = jStar
            · subst i
              exact le_trans ha_le_z (le_of_lt hhigh)
            · by_cases hi2 : i = z
              · subst i
                rw [hB_eq_A z hz_ne, hw2z]
                have hinc : tokenHeight dA p z (workDone A₁ z k) ≤
                    tokenHeight dA p z (workDone A₁ z k + 1) := by
                  simp only [tokenHeight]; push_cast; linarith
                exact le_trans ha_le_z hinc
              · have hwi_eq : workDone A₂ i k = workDone A₁ i k := hother i hi1 hi2
                rw [hB_eq_A i hi1, hwi_eq]
                have hi_act1 : IsActive r p A₁ i k :=
                  (isActive_iff r p A₁ i k).mpr
                    ⟨hi.1, by rw [← hwi_eq, workDone_coupledSchedule_eq]; exact hi.2⟩
                exact ha_min i hi_act1
          subst c
          right
          have hne1_j : A₁ k ≠ some jStar := by rw [hA₁k]; simp [ha_ne_j]
          have hne2_j : A₂ k ≠ some jStar := by rw [hA₂k']; simp [ha_ne_j]
          have hne1_z : A₁ k ≠ some z := by rw [hA₁k]; simp [ha_z]
          have hne2_z : A₂ k ≠ some z := by rw [hA₂k']; simp [ha_z]
          refine ⟨?_, z, hz_ne, ?_, ?_, ?_, ?_⟩
          · dsimp only
            rw [workDone_succ_of_ne A₁ hne1_j, workDone_succ_of_ne A₂ hne2_j, hw1j]
          · dsimp only
            rw [workDone_succ_of_ne A₂ hne2_z, workDone_succ_of_ne A₁ hne1_z, hw2z]
          · intro i hij hiz
            dsimp only
            by_cases hia : i = a
            · subst i
              rw [workDone_succ_eq_self A₂ hA₂k', workDone_succ_eq_self A₁ hA₁k, hwa_eq]
            · have hne1 : A₁ k ≠ some i := by rw [hA₁k]; simp [Ne.symm hia]
              have hne2 : A₂ k ≠ some i := by rw [hA₂k']; simp [Ne.symm hia]
              rw [workDone_succ_of_ne A₂ hne2, workDone_succ_of_ne A₁ hne1, hother i hij hiz]
          · dsimp only
            rw [workDone_succ_of_ne A₂ hne2_j, workDone_succ_of_ne A₁ hne1_z]
            exact hlow
          · dsimp only
            rw [workDone_succ_of_ne A₁ hne1_z, workDone_succ_of_ne A₂ hne2_j]
            exact hhigh
  have hA₂_done : ∀ i, workDone A₂ i H = p i := by
    rcases hinv H with h0 | ⟨_, z, _, hw2z, _, _, _⟩
    · dsimp only at h0
      intro i; rw [h0 i, hA₁_done i]
    · dsimp only at hw2z
      have h1 := hA₁_done z
      have h2 := hA₂_wle H z
      omega
  have hA₂_idle : ∀ t, H ≤ t → A₂ t = none := by
    intro t ht
    apply ((coupledStep_spec' d r p jStar d₂ A₁ t _).2 _).1
    rintro ⟨i, _, hwi⟩
    rw [← workDone_coupledSchedule_eq] at hwi
    change workDone A₂ i t < p i at hwi
    have hge := workDone_mono A₂ i ht
    rw [hA₂_done i] at hge
    omega
  have hA₂_val : IsValidSchedule r p A₂ :=
    (isValidSchedule_iff r p A₂).mpr ⟨H, hA₂_idle, hA₂_rel, hA₂_done⟩
  -- Now prove at most 1 job i ≠ jStar has c₂(i) < d i ≤ c₁(i)
  let L₁ : Finset ι := Finset.univ.filter (fun i ↦ i ≠ jStar ∧ d i ≤ (completionTime A₁ i : ℝ))
  let L₂ : Finset ι := Finset.univ.filter (fun i ↦ i ≠ jStar ∧ d i ≤ (completionTime A₂ i : ℝ))
  let Diff : Finset ι := L₁ \ L₂
  have hDiff_card : Diff.card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    rcases Finset.one_lt_card.mp hgt with ⟨a0, ha0, b0, hb0, hab0⟩
    have hprops : ∀ i ∈ Diff,
        i ≠ jStar ∧ (completionTime A₂ i : ℝ) < d i ∧ d i ≤ (completionTime A₁ i : ℝ) := by
      intro i hi
      have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have h2 := (Finset.mem_sdiff.mp hi).2
      have hlt : (completionTime A₂ i : ℝ) < d i := by
        by_contra hge
        push Not at hge
        exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1.1, hge⟩)
      exact ⟨h1.1, hlt, h1.2⟩
    have hstate1_on_Ico : ∀ i ∈ Diff, ∀ t,
        completionTime A₂ i ≤ t → t < completionTime A₁ i →
        workDone A₁ jStar t = workDone A₂ jStar t + 1 ∧
        workDone A₂ i t = workDone A₁ i t + 1 ∧
        tokenHeight dA p jStar (workDone A₂ jStar t) ≤ tokenHeight dA p i (workDone A₁ i t) := by
      intro i hi t ht1 ht2
      have hw2 : workDone A₂ i t = p i :=
        workDone_eq_procTime_of_ge_completionTime hA₂_val (hp i) ht1
      have hw1 : workDone A₁ i t < p i := (workDone_lt_procTime_iff hA₁_val (hp i) t).mpr ht2
      rcases hinv t with h0 | ⟨hw1j, z, _, hw2z, hother, hlow, _⟩
      · dsimp only at h0
        have := h0 i; omega
      · dsimp only at hw1j hw2z hother hlow
        have hiz : i = z := by
          by_contra hne
          have := hother i (hprops i hi).1 hne
          omega
        subst z
        exact ⟨hw1j, hw2z, hlow⟩
    have hdisj_Ico : completionTime A₁ a0 ≤ completionTime A₂ b0 ∨
        completionTime A₁ b0 ≤ completionTime A₂ a0 := by
      by_contra hno
      push Not at hno
      let t0 := max (completionTime A₂ a0) (completionTime A₂ b0)
      have ha_in : completionTime A₂ a0 ≤ t0 ∧ t0 < completionTime A₁ a0 := by
        have hlt_a : completionTime A₂ a0 < completionTime A₁ a0 := by
          have := (hprops a0 ha0).2
          exact_mod_cast lt_of_lt_of_le this.1 this.2
        omega
      have hb_in : completionTime A₂ b0 ≤ t0 ∧ t0 < completionTime A₁ b0 := by
        have hlt_b : completionTime A₂ b0 < completionTime A₁ b0 := by
          have := (hprops b0 hb0).2
          exact_mod_cast lt_of_lt_of_le this.1 this.2
        omega
      have h1 := (hstate1_on_Ico a0 ha0 t0 ha_in.1 ha_in.2).2.1
      have h2 := (hstate1_on_Ico b0 hb0 t0 hb_in.1 hb_in.2).2.1
      rcases hinv t0 with h0 | ⟨_, z, _, _, hother, _, _⟩
      · dsimp only at h0
        have := h0 a0; omega
      · dsimp only at hother
        have ha_z : a0 = z := by
          by_contra hne; have := hother a0 (hprops a0 ha0).1 hne; omega
        have hb_z : b0 = z := by
          by_contra hne; have := hother b0 (hprops b0 hb0).1 hne; omega
        exact hab0 (ha_z.trans hb_z.symm)
    -- Choose ordered pair (a, b) with completionTime A₁ a ≤ completionTime A₂ b
    have hpair : ∃ a b : ι, a ∈ Diff ∧ b ∈ Diff ∧ completionTime A₁ a ≤ completionTime A₂ b := by
      rcases hdisj_Ico with h | h
      · exact ⟨a0, b0, ha0, hb0, h⟩
      · exact ⟨b0, a0, hb0, ha0, h⟩
    rcases hpair with ⟨a, b, ha, hb, hab_ord⟩
    rcases hprops a ha with ⟨ha_ne, ha_c2_lt, ha_d_le⟩
    rcases hprops b hb with ⟨hb_ne, hb_c2_lt, hb_d_le⟩
    have hc1a_pos : 0 < completionTime A₁ a := (completionTime_spec hA₁_val (hp a)).1
    have hc2b_pos : 0 < completionTime A₂ b := (completionTime_spec hA₂_val (hp b)).1
    let t_a : ℕ := completionTime A₁ a - 1
    let s_b : ℕ := completionTime A₂ b - 1
    have hta_succ : t_a + 1 = completionTime A₁ a := Nat.sub_add_cancel hc1a_pos
    have hsb_succ : s_b + 1 = completionTime A₂ b := Nat.sub_add_cancel hc2b_pos
    have hta_le_sb : t_a ≤ s_b := by omega
    -- Bound 1: M - p jStar + workDone A₂ jStar t_a ≤ t_a
    have hta_ge_c2a : completionTime A₂ a ≤ t_a := by
      have : completionTime A₂ a < completionTime A₁ a := by
        exact_mod_cast lt_of_lt_of_le ha_c2_lt ha_d_le
      omega
    have hst_ta := hstate1_on_Ico a ha t_a hta_ge_c2a (by omega)
    have hcomp_a := (completionTime_eq_succ_iff hA₁_val (hp a) t_a).mp hta_succ.symm
    have hKa_le : M - (p jStar : ℤ) + (workDone A₂ jStar t_a : ℤ) ≤ (t_a : ℤ) := by
      have hlow := hst_ta.2.2
      rw [hA_jStar, hA_eq_d a ha_ne] at hlow
      have hwa_cast : (workDone A₁ a t_a : ℝ) + 1 = (p a : ℝ) := by exact_mod_cast hcomp_a.2
      have hta_cast : (t_a : ℝ) + 1 = (completionTime A₁ a : ℝ) := by exact_mod_cast hta_succ
      have hreal : ((M - (p jStar : ℤ) + (workDone A₂ jStar t_a : ℤ) : ℤ) : ℝ) <
          ((t_a : ℤ) + 1 : ℝ) := by
        push_cast
        linarith
      have hint : M - (p jStar : ℤ) + (workDone A₂ jStar t_a : ℤ) < (t_a : ℤ) + 1 := by
        exact_mod_cast hreal
      omega
    -- Bound 2: s_b + 1 ≤ M - p jStar + workDone A₂ jStar s_b
    have hsb_c1b : completionTime A₂ b < completionTime A₁ b := by
      exact_mod_cast lt_of_lt_of_le hb_c2_lt hb_d_le
    have hst_sb1 := hstate1_on_Ico b hb (completionTime A₂ b) le_rfl hsb_c1b
    have hj_act_sb : IsActive r p A₂ jStar s_b := by
      refine (isActive_iff r p A₂ jStar s_b).mpr ⟨?_, ?_⟩
      · have hw1_pos : 0 < workDone A₁ jStar t_a := by omega
        have hr_le : r jStar ≤ t_a := by
          by_contra hgt_r
          push Not at hgt_r
          have := workDone_eq_zero_of_le_release hA₁_rel jStar (le_of_lt hgt_r)
          omega
        omega
      · have hw_mono : workDone A₂ jStar s_b ≤ workDone A₂ jStar (completionTime A₂ b) :=
          workDone_mono A₂ jStar (by omega)
        have hw1_le : workDone A₁ jStar (completionTime A₂ b) ≤ p jStar :=
          workDone_le_procTime hA₁_val jStar _
        omega
    have hcomp_b := (completionTime_eq_succ_iff hA₂_val (hp b) s_b).mp hsb_succ.symm
    have hllf_sb := (isLLF_iff dB r p A₂).mp hA₂_llf s_b ⟨jStar, hj_act_sb⟩
    rcases hllf_sb with ⟨c0, hA₂_sb, _, hc0_min⟩
    rw [hcomp_b.1] at hA₂_sb
    have hc0_b : c0 = b := (Option.some.inj hA₂_sb).symm
    subst c0
    have hbj_le : tokenHeight dB p b (workDone A₂ b s_b) ≤
        tokenHeight dB p jStar (workDone A₂ jStar s_b) := hc0_min jStar hj_act_sb
    have hKb_ge : (s_b : ℤ) + 1 ≤ M - (p jStar : ℤ) + (workDone A₂ jStar s_b : ℤ) := by
      rw [hB_eq_A b hb_ne, hA_eq_d b hb_ne, hB_jStar, hd₂] at hbj_le
      have hwb_cast : (workDone A₂ b s_b : ℝ) + 1 = (p b : ℝ) := by exact_mod_cast hcomp_b.2
      have hsb_cast : ((completionTime A₂ b : ℤ) : ℝ) < d b := by exact_mod_cast hb_c2_lt
      have havoid := hε_avoid b hb_ne (completionTime A₂ b : ℤ) hsb_cast
      have hsb_real : ((completionTime A₂ b : ℤ) : ℝ) = (s_b : ℝ) + 1 := by
        exact_mod_cast hsb_succ.symm
      have hreal : ((s_b : ℤ) : ℝ) <
          ((M - (p jStar : ℤ) + (workDone A₂ jStar s_b : ℤ) : ℤ) : ℝ) := by
        push_cast
        linarith
      have hint : (s_b : ℤ) < M - (p jStar : ℤ) + (workDone A₂ jStar s_b : ℤ) := by
        exact_mod_cast hreal
      omega
    -- Contradiction with workDone A₂ jStar s_b - workDone A₂ jStar t_a ≤ s_b - t_a
    have hsub := sum_workDone_sub_le A₂ {jStar} hta_le_sb
    rw [Finset.sum_singleton] at hsub
    have hmono := workDone_mono A₂ jStar hta_le_sb
    omega
  refine ⟨A₂, hA₂_val, hA₂_llf, ?_⟩
  have hsub : L₁ ⊆ L₂ ∪ Diff := by
    intro i hi
    by_cases h2 : i ∈ L₂
    · exact Finset.mem_union_left _ h2
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h2⟩)
  calc L₁.card ≤ (L₂ ∪ Diff).card := Finset.card_le_card hsub
    _ ≤ L₂.card + Diff.card := Finset.card_union_le L₂ Diff
    _ ≤ L₂.card + 1 := Nat.add_le_add_left hDiff_card L₂.card

/-- Raising one job's deadline `d jStar` to `c + ε` (when `d jStar ≤ c`) increases `lateCount`
by at most `L + 1`, where `L = (c - ⌈d jStar⌉ + 1).toNat`. -/
private lemma llf_raise_one_job {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (r p : ι → ℕ) (hp : ∀ i, 0 < p i) (jStar : ι)
    {c : ℕ} (hlate : d jStar ≤ (c : ℝ))
    {A : Schedule ι} (hA_val : IsValidSchedule r p A) (hA_llf : IsLLF d r p A) :
    ∃ (d' : ℝ) (A' : Schedule ι),
      (c : ℝ) < d' ∧
      IsValidSchedule r p A' ∧
      IsLLF (Function.update d jStar d') r p A' ∧
      lateCount d A ≤
        lateCount (Function.update d jStar d') A' +
        (Int.toNat ((c : ℤ) - ⌈d jStar⌉ + 1) + 1) := by
  classical
  let D : ℤ := ⌈d jStar⌉
  have hD_ge : d jStar ≤ (D : ℝ) := Int.le_ceil (d jStar)
  have hD_lt : (D : ℝ) < d jStar + 1 := Int.ceil_lt_add_one (d jStar)
  have hD_le_c : D ≤ (c : ℤ) := Int.ceil_le.mpr hlate
  let L : ℕ := Int.toNat ((c : ℤ) - D + 1)
  have hL_cast : (L : ℤ) = (c : ℤ) - D + 1 := Int.toNat_of_nonneg (by omega)
  have hL_pos : 0 < L := by omega
  obtain ⟨ε, hε_pos, hε_lt1, hε_bound, hε_avoid⟩ :=
    exists_good_eps d jStar (bound := d jStar + 1 - (D : ℝ)) (by linarith)
  -- Step 1: d jStar -> D + ε
  have hA_llf0 : IsLLF (Function.update d jStar (d jStar)) r p A := by
    rwa [Function.update_eq_self]
  obtain ⟨A₁, hA₁_val, hA₁_llf, hcard₁⟩ :=
    llf_step_late_count_le d r p hp jStar (d₁ := d jStar) (d₂ := (D : ℝ) + ε) (M := D) (ε := ε)
      (by linarith) (by linarith) rfl hε_pos hε_lt1 hε_avoid hA_val hA_llf0
  -- Steps 2..L: iterate +1 (L - 1) times from D + ε to D + (L - 1) + ε
  have hiter : ∀ m : ℕ, ∃ Am : Schedule ι,
      IsValidSchedule r p Am ∧
      IsLLF (Function.update d jStar (((D + (m : ℤ) : ℤ) : ℝ) + ε)) r p Am ∧
      (Finset.univ.filter (fun i ↦ i ≠ jStar ∧ d i ≤ (completionTime A₁ i : ℝ))).card ≤
      (Finset.univ.filter (fun i ↦ i ≠ jStar ∧ d i ≤ (completionTime Am i : ℝ))).card + m := by
    intro m
    induction m with
    | zero =>
      refine ⟨A₁, hA₁_val, ?_, by simp⟩
      simpa using hA₁_llf
    | succ k ih =>
      rcases ih with ⟨Ak, hAk_val, hAk_llf, hAk_card⟩
      obtain ⟨Ak', hAk'_val, hAk'_llf, hstep⟩ :=
        llf_step_late_count_le d r p hp jStar
          (d₁ := ((D + (k : ℤ) : ℤ) : ℝ) + ε) (d₂ := ((D + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) + ε)
          (M := D + ((k + 1 : ℕ) : ℤ)) (ε := ε)
          (by push_cast; linarith) (by push_cast; linarith) rfl hε_pos hε_lt1 hε_avoid
          hAk_val hAk_llf
      refine ⟨Ak', hAk'_val, hAk'_llf, ?_⟩
      omega
  obtain ⟨A', hA'_val, hA'_llf, hiter_card⟩ := hiter (L - 1)
  let d' : ℝ := ((D + ((L - 1 : ℕ) : ℤ) : ℤ) : ℝ) + ε
  have hd'_gt : (c : ℝ) < d' := by
    dsimp only [d']
    have hEq : D + ((L - 1 : ℕ) : ℤ) = (c : ℤ) := by omega
    rw [hEq]
    push_cast
    linarith
  refine ⟨d', A', hd'_gt, hA'_val, hA'_llf, ?_⟩
  let S0 := Finset.univ.filter (fun i ↦ d i ≤ (completionTime A i : ℝ))
  let S0_ne := Finset.univ.filter (fun i ↦ i ≠ jStar ∧ d i ≤ (completionTime A i : ℝ))
  let S'_ne := Finset.univ.filter (fun i ↦ i ≠ jStar ∧ d i ≤ (completionTime A' i : ℝ))
  let S' := Finset.univ.filter (fun i ↦ Function.update d jStar d' i ≤ (completionTime A' i : ℝ))
  have hlc0 : lateCount d A = S0.card :=
    lateCount_eq_card_of_mem_iff d A S0 fun i ↦ by simp [S0]
  have hlc' : lateCount (Function.update d jStar d') A' = S'.card :=
    lateCount_eq_card_of_mem_iff (Function.update d jStar d') A' S' fun i ↦ by simp [S']
  have h1 : S0.card ≤ S0_ne.card + 1 := by
    have hsub : S0 ⊆ insert jStar S0_ne := by
      intro i hi
      by_cases hij : i = jStar
      · subst hij; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij, (Finset.mem_filter.mp hi).2⟩)
    calc S0.card ≤ (insert jStar S0_ne).card := Finset.card_le_card hsub
      _ ≤ S0_ne.card + 1 := Finset.card_insert_le _ _
  have h2 : S'_ne.card ≤ S'.card := by
    refine Finset.card_le_card fun i hi ↦ ?_
    rcases (Finset.mem_filter.mp hi).2 with ⟨hij, hle⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    rwa [Function.update_of_ne hij]
  rw [hlc0, hlc']
  let S1_ne := Finset.univ.filter (fun i ↦ i ≠ jStar ∧ d i ≤ (completionTime A₁ i : ℝ))
  have hcard1' : S0_ne.card ≤ S1_ne.card + 1 := by convert hcard₁
  have hiter' : S1_ne.card ≤ S'_ne.card + (L - 1) := by convert hiter_card
  have hL_eq : L = Int.toNat ((c : ℤ) - ⌈d jStar⌉ + 1) := rfl
  omega

/-- Pointwise tail-count bound for LLF schedules: for any real deadlines `d`, valid LLF schedule
`A`, and valid schedule `S`, `lateCount d A ≤ lateCount d S + totalExcessLateness d S`. -/
theorem llf_tail_count_le {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (r p : ι → ℕ) (hp : ∀ i, 0 < p i) {A S : Schedule ι}
    (hA_val : IsValidSchedule r p A) (hA_llf : IsLLF d r p A)
    (hS_val : IsValidSchedule r p S) :
    lateCount d A ≤ lateCount d S + totalExcessLateness d S := by
  classical
  have hmain : ∀ (F : Finset ι) (dCur : ι → ℝ) (ACur : Schedule ι),
      (∀ i, i ∉ F → (completionTime S i : ℝ) < dCur i) →
      (∀ i ∈ F, dCur i ≤ (completionTime S i : ℝ)) →
      IsValidSchedule r p ACur →
      IsLLF dCur r p ACur →
      lateCount dCur ACur ≤
        F.card + ∑ i ∈ F, Int.toNat ((completionTime S i : ℤ) - ⌈dCur i⌉ + 1) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro dCur ACur hall _ hval hllf
      have hon : ∀ i, (completionTime ACur i : ℝ) < dCur i :=
        llf_all_on_time_of_valid hp hval hllf hS_val (fun i ↦ hall i (Finset.notMem_empty i))
      have h0 : lateCount dCur ACur = 0 := by
        rw [lateCount_eq_card_of_mem_iff dCur ACur ∅]
        · simp
        · intro i
          simp only [Finset.notMem_empty, false_iff, not_le]
          exact hon i
      rw [h0]
      simp
    | @insert j F' hjF' ih =>
      intro dCur ACur hout hin hval hllf
      have hj_late : dCur j ≤ (completionTime S j : ℝ) := hin j (Finset.mem_insert_self j F')
      obtain ⟨d', A', hd'_gt, hA'_val, hA'_llf, hstep⟩ :=
        llf_raise_one_job dCur r p hp j hj_late hval hllf
      have hout' : ∀ i, i ∉ F' → (completionTime S i : ℝ) < Function.update dCur j d' i := by
        intro i hi
        by_cases hij : i = j
        · subst i; simpa using hd'_gt
        · rw [Function.update_of_ne hij]
          exact hout i (fun hm ↦ by
            rcases Finset.mem_insert.mp hm with rfl | hm'
            · exact hij rfl
            · exact hi hm')
      have hin' : ∀ i ∈ F', Function.update dCur j d' i ≤ (completionTime S i : ℝ) := by
        intro i hi
        have hij : i ≠ j := fun h ↦ hjF' (h ▸ hi)
        rw [Function.update_of_ne hij]
        exact hin i (Finset.mem_insert_of_mem hi)
      have hrec := ih (Function.update dCur j d') A' hout' hin' hA'_val hA'_llf
      have hsum_eq :
          ∑ i ∈ F', Int.toNat ((completionTime S i : ℤ) - ⌈Function.update dCur j d' i⌉ + 1) =
          ∑ i ∈ F', Int.toNat ((completionTime S i : ℤ) - ⌈dCur i⌉ + 1) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := fun h ↦ hjF' (h ▸ hi)
        rw [Function.update_of_ne hij]
      rw [hsum_eq] at hrec
      rw [Finset.card_insert_of_notMem hjF', Finset.sum_insert hjF']
      omega
  let F := Finset.univ.filter (fun i ↦ d i ≤ (completionTime S i : ℝ))
  have hlcS : lateCount d S = F.card := lateCount_eq_card_of_mem_iff d S F fun i ↦ by simp [F]
  have htotS : totalExcessLateness d S =
      ∑ i ∈ F, Int.toNat ((completionTime S i : ℤ) - ⌈d i⌉ + 1) := by
    rw [totalExcessLateness_eq_sum]
    have hsum : ∑ i ∈ F, Int.toNat ((completionTime S i : ℤ) - ⌈d i⌉ + 1) =
        ∑ i : ι, if d i ≤ (completionTime S i : ℝ)
          then Int.toNat ((completionTime S i : ℤ) - ⌈d i⌉ + 1) else 0 := by
      rw [← Finset.sum_filter]
    rw [hsum]
  rw [hlcS, htotS]
  refine hmain F d A ?_ ?_ hA_val hA_llf
  · intro i hi
    by_contra hge
    push Not at hge
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2

end CoupledInterleaving

end Papers.arxiv_2301_10377
