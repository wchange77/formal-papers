module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Fu, Yumei Huo, Hairong Zhao, "Streaming
   Algorithms for Multitasking Scheduling with Shared Processing", arXiv:2204.01970,
   https://arxiv.org/abs/2204.01970. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.Scheduling.IdenticalMachines
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multitasking Scheduling with Shared Processing: Problem Model and Capacity Search

Formalizes the scheduling model $P_m \mid \text{share}, e_{i,k} \ge e_0 \text{ for } i \le m_1
\mid C_{\max}$ from Section 1.1 and Section 2.1 of `arXiv:2204.01970` (`main.tex:105-124`,
`180-183`, `317-321`), together with precomputed piecewise-linear machine capacity tables and
logarithmic-time binary search in `Cslib.Algorithms.Lean.TimeM`.

## Main definitions

* `Papers.arxiv_2204_01970.MachineProfile`: piecewise-constant sharing-ratio profile on a machine.
* `Papers.arxiv_2204_01970.MachineProfile.capacity`: cumulative primary-job capacity $A_i(t)$.
* `Papers.arxiv_2204_01970.MachineProfile.invCapacity`: exact inverse $A_i^{-1}(w)$.
* `Papers.arxiv_2204_01970.MachineConfig`: $m$-machine configuration with lower bound $e_0$ on
  the first $m_1$ machines.
* `Papers.arxiv_2204_01970.ValidSchedule`: uninterrupted non-overlapping schedule of primary jobs.
* `Papers.arxiv_2204_01970.optMakespan`: optimal makespan $C_{\max}^*$.
* `Papers.arxiv_2204_01970.CapacityTable`, `buildConfigTablesT`, `evalCapacityBST`: precomputed
  prefix capacity tables and $O(\log k_i)$ binary-search evaluation in `TimeM ℕ`.

## Main results

* `optMakespan_le_makespan`, `exists_validSchedule_optMakespan`: exact equivalence between
  valid non-overlapping schedules and assignment makespan minimization.
* `sum_le_mul_optMakespan`, `proc_le_optMakespan`, `optMakespan_le_div_e₀`: fundamental lower
  and upper bounds $P / m \le C_{\max}^* \le P / e_0$ and $p_j \le C_{\max}^*$.
* `evalCapacityBST_ret`, `evalCapacityBST_time_le`: correctness and logarithmic time bound of
  binary search for $A_i(t)$.
-/

public section

namespace Papers.arxiv_2204_01970

open Finset
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.Scheduling (load prefixLoad)

/-! ### Machine sharing-ratio profiles and capacity functions -/

/-- A machine's piecewise-constant sharing-ratio profile over `(0, ∞)`.
Each entry `(t_k, e_k)` in `segments` gives sharing ratio `e_k ∈ (0, 1]` on `(t_{k-1}, t_k]`
(with `t_0 = 0`), and `tailRate ∈ (0, 1]` applies on `(t_last, ∞)`. -/
@[ext]
structure MachineProfile where
  /-- Finite sorted segments `(t_k, e_k)` in increasing order of endpoint `t_k`. -/
  segments : List (ℝ × ℝ)
  /-- Sharing ratio on the unbounded tail interval `(t_last, ∞)`. -/
  tailRate : ℝ
  /-- Breakpoints `0 < t_1 < t_2 < ... < t_r` are strictly increasing. -/
  endpoints_strict : List.Pairwise (· < ·) (0 :: segments.map Prod.fst)
  /-- Every finite segment has strictly positive sharing ratio. -/
  rates_pos : ∀ seg ∈ segments, 0 < seg.2
  /-- Every finite segment has sharing ratio at most `1`. -/
  rates_le_one : ∀ seg ∈ segments, seg.2 ≤ 1
  /-- The tail sharing ratio is strictly positive. -/
  tailRate_pos : 0 < tailRate
  /-- The tail sharing ratio is at most `1`. -/
  tailRate_le_one : tailRate ≤ 1

namespace MachineProfile

/-- A machine with full capacity `1` at all times (no routine jobs). -/
def fullCapacity : MachineProfile where
  segments := []
  tailRate := 1
  endpoints_strict := List.pairwise_singleton _ _
  rates_pos := by intro _ h; cases h
  rates_le_one := by intro _ h; cases h
  tailRate_pos := zero_lt_one
  tailRate_le_one := le_rfl

instance : Inhabited MachineProfile := ⟨fullCapacity⟩

/-- Every sharing ratio on machine `M` is bounded below by `e₀`. -/
def HasLowerBound (M : MachineProfile) (e₀ : ℝ) : Prop :=
  (∀ seg ∈ M.segments, e₀ ≤ seg.2) ∧ e₀ ≤ M.tailRate

/-- Characterization of `HasLowerBound`. -/
theorem hasLowerBound_iff (M : MachineProfile) (e₀ : ℝ) :
    M.HasLowerBound e₀ ↔ (∀ seg ∈ M.segments, e₀ ≤ seg.2) ∧ e₀ ≤ M.tailRate :=
  Iff.rfl

/-- `fullCapacity` has lower bound `e₀` whenever `e₀ ≤ 1`. -/
theorem fullCapacity_hasLowerBound {e₀ : ℝ} (he₀ : e₀ ≤ 1) :
    fullCapacity.HasLowerBound e₀ :=
  And.intro (fun _ h => nomatch h) he₀

/-- Recursive helper computing cumulative capacity from `(prevT, acc)` across remaining segments. -/
noncomputable def capacityAux (prevT acc tailRate : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], t => acc + (t - prevT) * tailRate
  | (tEnd, e) :: rest, t =>
    if t ≤ tEnd then acc + (t - prevT) * e
    else capacityAux tEnd (acc + (tEnd - prevT) * e) tailRate rest t

/-- Total primary-job processing capacity `A_i(t)` available during `(0, t]` on machine `M`
(defined as `0` for `t ≤ 0`). -/
noncomputable def capacity (M : MachineProfile) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else capacityAux 0 0 M.tailRate M.segments t

/-- Recursive helper computing the exact inverse `A_i⁻¹(w)` from `(prevT, acc)`. -/
noncomputable def invCapacityAux (prevT acc tailRate : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], w => prevT + (w - acc) / tailRate
  | (tEnd, e) :: rest, w =>
    let acc' := acc + (tEnd - prevT) * e
    if w ≤ acc' then prevT + (w - acc) / e
    else invCapacityAux tEnd acc' tailRate rest w

/-- Exact completion time `A_i⁻¹(w)` required to process total primary-job work `w ≥ 0` on
machine `M` without idle time (defined as `0` for `w ≤ 0`). -/
noncomputable def invCapacity (M : MachineProfile) (w : ℝ) : ℝ :=
  if w ≤ 0 then 0 else invCapacityAux 0 0 M.tailRate M.segments w

private theorem capacityAux_at_prevT (prevT acc tailRate : ℝ) (segs : List (ℝ × ℝ))
    (hchain : List.Pairwise (· < ·) (prevT :: segs.map Prod.fst)) :
    capacityAux prevT acc tailRate segs prevT = acc := by
  cases segs with
  | nil => simp [capacityAux]
  | cons seg rest =>
    rcases seg with ⟨tEnd, e⟩
    have hlt : prevT < tEnd := (List.pairwise_cons.1 hchain).1 tEnd (by simp)
    simp [capacityAux, le_of_lt hlt]

private theorem capacityAux_sub_bounds (prevT acc tailRate eLo eHi : ℝ) (segs : List (ℝ × ℝ))
    (hchain : List.Pairwise (· < ·) (prevT :: segs.map Prod.fst))
    (hlo : (∀ seg ∈ segs, eLo ≤ seg.2) ∧ eLo ≤ tailRate)
    (hhi : (∀ seg ∈ segs, seg.2 ≤ eHi) ∧ tailRate ≤ eHi)
    {t₁ t₂ : ℝ} (ht₁ : prevT ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    eLo * (t₂ - t₁) ≤
      capacityAux prevT acc tailRate segs t₂ - capacityAux prevT acc tailRate segs t₁ ∧
    capacityAux prevT acc tailRate segs t₂ - capacityAux prevT acc tailRate segs t₁ ≤
      eHi * (t₂ - t₁) := by
  induction segs generalizing prevT acc t₁ t₂ with
  | nil =>
    simp only [capacityAux]
    have hdiff : (acc + (t₂ - prevT) * tailRate) - (acc + (t₁ - prevT) * tailRate) =
        tailRate * (t₂ - t₁) := by ring
    rw [hdiff]
    have hnn : 0 ≤ t₂ - t₁ := sub_nonneg.2 ht₁₂
    exact ⟨mul_le_mul_of_nonneg_right hlo.2 hnn, mul_le_mul_of_nonneg_right hhi.2 hnn⟩
  | cons seg rest ih =>
    rcases seg with ⟨tEnd, e⟩
    have hcons := List.pairwise_cons.1 hchain
    have hchain' : List.Pairwise (· < ·) (tEnd :: rest.map Prod.fst) := hcons.2
    have heLo : eLo ≤ e := hlo.1 (tEnd, e) (by simp)
    have heHi : e ≤ eHi := hhi.1 (tEnd, e) (by simp)
    have hlo' : (∀ s ∈ rest, eLo ≤ s.2) ∧ eLo ≤ tailRate :=
      ⟨fun s hs => hlo.1 s (by simp [hs]), hlo.2⟩
    have hhi' : (∀ s ∈ rest, s.2 ≤ eHi) ∧ tailRate ≤ eHi :=
      ⟨fun s hs => hhi.1 s (by simp [hs]), hhi.2⟩
    simp only [capacityAux]
    by_cases h₂ : t₂ ≤ tEnd
    · have h₁ : t₁ ≤ tEnd := ht₁₂.trans h₂
      simp only [h₁, h₂, ↓reduceIte]
      have hdiff : (acc + (t₂ - prevT) * e) - (acc + (t₁ - prevT) * e) = e * (t₂ - t₁) := by ring
      rw [hdiff]
      have hnn : 0 ≤ t₂ - t₁ := sub_nonneg.2 ht₁₂
      exact ⟨mul_le_mul_of_nonneg_right heLo hnn, mul_le_mul_of_nonneg_right heHi hnn⟩
    · by_cases h₁ : t₁ ≤ tEnd
      · simp only [h₁, h₂, ↓reduceIte]
        have hEnd_lt : tEnd ≤ t₂ := le_of_not_ge h₂
        have hrest := ih tEnd (acc + (tEnd - prevT) * e) hchain' hlo' hhi' le_rfl hEnd_lt
        rw [capacityAux_at_prevT tEnd (acc + (tEnd - prevT) * e) tailRate rest hchain'] at hrest
        have hnn1 : 0 ≤ tEnd - t₁ := sub_nonneg.2 h₁
        have hlo1 : eLo * (tEnd - t₁) ≤ e * (tEnd - t₁) := mul_le_mul_of_nonneg_right heLo hnn1
        have hhi1 : e * (tEnd - t₁) ≤ eHi * (tEnd - t₁) := mul_le_mul_of_nonneg_right heHi hnn1
        constructor <;> linarith
      · simp only [h₁, h₂, ↓reduceIte]
        exact ih tEnd (acc + (tEnd - prevT) * e) hchain' hlo' hhi' (le_of_not_ge h₁) ht₁₂

private theorem exists_pos_lowerBound (M : MachineProfile) :
    ∃ eMin > 0, M.HasLowerBound eMin := by
  have haux : ∀ (l : List (ℝ × ℝ)), (∀ s ∈ l, 0 < s.2) →
      ∃ e > 0, (∀ s ∈ l, e ≤ s.2) ∧ e ≤ M.tailRate := by
    intro l hl
    induction l with
    | nil => exact ⟨M.tailRate, M.tailRate_pos, (fun _ h => nomatch h), le_rfl⟩
    | cons hd tl iht =>
      obtain ⟨e, hepos, htl, htail⟩ := iht (fun s hs => hl s (by simp [hs]))
      refine ⟨min hd.2 e, lt_min (hl hd (by simp)) hepos, ?_, (min_le_right _ _).trans htail⟩
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (htl s hs')
  exact haux M.segments M.rates_pos

/-- Capacity at time `0` is `0`. -/
@[simp]
theorem capacity_zero (M : MachineProfile) : M.capacity 0 = 0 := by
  simp [capacity]

/-- Capacity at any nonpositive time is `0`. -/
theorem capacity_of_nonpos (M : MachineProfile) {t : ℝ} (ht : t ≤ 0) : M.capacity t = 0 := by
  simp [capacity, ht]

/-- For `t ≥ 0`, `M.capacity t` equals `capacityAux 0 0 M.tailRate M.segments t`. -/
theorem capacity_eq_aux (M : MachineProfile) {t : ℝ} (ht : 0 ≤ t) :
    M.capacity t = capacityAux 0 0 M.tailRate M.segments t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [capacity, capacityAux_at_prevT 0 0 M.tailRate M.segments M.endpoints_strict]
  · simp [capacity, not_le.2 hpos]

/-- On a full-capacity machine, `A_i(t) = t` for `t ≥ 0`. -/
theorem capacity_fullCapacity {t : ℝ} (ht : 0 ≤ t) : fullCapacity.capacity t = t := by
  rw [capacity_eq_aux fullCapacity ht]
  simp [fullCapacity, capacityAux]

/-- On any interval `[t₁, t₂] ⊆ [0, ∞)`, `A_i(t₂) - A_i(t₁) ≤ t₂ - t₁`. -/
theorem capacity_sub_le (M : MachineProfile) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    M.capacity t₂ - M.capacity t₁ ≤ t₂ - t₁ := by
  rw [capacity_eq_aux M (ht₁.trans ht₁₂), capacity_eq_aux M ht₁]
  obtain ⟨eMin, _, hlo⟩ := M.exists_pos_lowerBound
  have hb := capacityAux_sub_bounds 0 0 M.tailRate eMin 1 M.segments M.endpoints_strict
    hlo ⟨M.rates_le_one, M.tailRate_le_one⟩ ht₁ ht₁₂
  linarith [hb.2]

/-- For every `t ≥ 0`, `A_i(t) ≤ t` since all sharing ratios are at most `1`. -/
theorem capacity_le_self (M : MachineProfile) {t : ℝ} (ht : 0 ≤ t) : M.capacity t ≤ t := by
  have h := M.capacity_sub_le le_rfl ht
  rw [capacity_zero, sub_zero, sub_zero] at h
  exact h

/-- If all sharing ratios on `M` are at least `e₀`, then `e₀ * (t₂ - t₁) ≤ A_i(t₂) - A_i(t₁)`. -/
theorem HasLowerBound.mul_sub_le_capacity_sub {M : MachineProfile} {e₀ : ℝ}
    (hM : M.HasLowerBound e₀) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    e₀ * (t₂ - t₁) ≤ M.capacity t₂ - M.capacity t₁ := by
  rw [capacity_eq_aux M (ht₁.trans ht₁₂), capacity_eq_aux M ht₁]
  exact (capacityAux_sub_bounds 0 0 M.tailRate e₀ 1 M.segments M.endpoints_strict
    hM ⟨M.rates_le_one, M.tailRate_le_one⟩ ht₁ ht₁₂).1

/-- If all sharing ratios on `M` are at least `e₀`, then `e₀ * t ≤ A_i(t)` for `t ≥ 0`. -/
theorem HasLowerBound.mul_le_capacity {M : MachineProfile} {e₀ : ℝ}
    (hM : M.HasLowerBound e₀) {t : ℝ} (ht : 0 ≤ t) : e₀ * t ≤ M.capacity t := by
  have h := hM.mul_sub_le_capacity_sub le_rfl ht
  rw [capacity_zero, sub_zero, sub_zero] at h
  exact h

/-- Machine capacity is always nonnegative. -/
theorem capacity_nonneg (M : MachineProfile) (t : ℝ) : 0 ≤ M.capacity t := by
  by_cases ht : t ≤ 0
  · rw [capacity_of_nonpos M ht]
  · push Not at ht
    obtain ⟨eMin, hepos, hlo⟩ := M.exists_pos_lowerBound
    exact le_trans (by positivity) (hlo.mul_le_capacity (le_of_lt ht))

/-- Machine capacity is monotone nondecreasing. -/
theorem capacity_mono (M : MachineProfile) : Monotone M.capacity := by
  intro t₁ t₂ ht₁₂
  by_cases h₁ : t₁ ≤ 0
  · rw [capacity_of_nonpos M h₁]
    exact M.capacity_nonneg t₂
  · push Not at h₁
    obtain ⟨eMin, hepos, hlo⟩ := M.exists_pos_lowerBound
    have hsub := hlo.mul_sub_le_capacity_sub (le_of_lt h₁) ht₁₂
    have hnn : 0 ≤ eMin * (t₂ - t₁) := mul_nonneg (le_of_lt hepos) (sub_nonneg.2 ht₁₂)
    linarith

/-- Machine capacity is strictly increasing on `[0, ∞)`. -/
theorem capacity_strictMonoOn (M : MachineProfile) : StrictMonoOn M.capacity (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  obtain ⟨eMin, hepos, hlo⟩ := M.exists_pos_lowerBound
  have hsub := hlo.mul_sub_le_capacity_sub ht₁ (le_of_lt ht₁₂)
  have hpos : 0 < eMin * (t₂ - t₁) := mul_pos hepos (sub_pos.2 ht₁₂)
  linarith

private theorem capacityAux_invCapacityAux (prevT acc tailRate : ℝ) (segs : List (ℝ × ℝ))
    (hchain : List.Pairwise (· < ·) (prevT :: segs.map Prod.fst))
    (hpos : ∀ seg ∈ segs, 0 < seg.2) (htail : 0 < tailRate)
    {w : ℝ} (hw : acc ≤ w) :
    prevT ≤ invCapacityAux prevT acc tailRate segs w ∧
    capacityAux prevT acc tailRate segs (invCapacityAux prevT acc tailRate segs w) = w := by
  induction segs generalizing prevT acc with
  | nil =>
    simp only [invCapacityAux, capacityAux]
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (w - acc) / tailRate := div_nonneg (sub_nonneg.2 hw) (le_of_lt htail)
      linarith
    · field_simp [ne_of_gt htail]
      ring
  | cons seg rest ih =>
    rcases seg with ⟨tEnd, e⟩
    have hcons := List.pairwise_cons.1 hchain
    have hlt : prevT < tEnd := hcons.1 tEnd (by simp)
    have he : 0 < e := hpos (tEnd, e) (by simp)
    simp only [invCapacityAux]
    set acc' := acc + (tEnd - prevT) * e
    by_cases hle : w ≤ acc'
    · simp only [hle, ↓reduceIte, capacityAux]
      have htEnd : prevT + (w - acc) / e ≤ tEnd := by
        rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ he]
        linarith
      have htPrev : prevT ≤ prevT + (w - acc) / e := by
        have : 0 ≤ (w - acc) / e := div_nonneg (sub_nonneg.2 hw) (le_of_lt he)
        linarith
      refine ⟨htPrev, ?_⟩
      simp only [htEnd, ↓reduceIte]
      field_simp [ne_of_gt he]
      ring
    · simp only [hle, ↓reduceIte, capacityAux]
      have hgt : acc' < w := lt_of_not_ge hle
      have hrec := ih tEnd acc' hcons.2 (fun s hs => hpos s (by simp [hs])) (le_of_lt hgt)
      have hgtT : ¬ invCapacityAux tEnd acc' tailRate rest w ≤ tEnd := by
        intro hleT
        have heqT : invCapacityAux tEnd acc' tailRate rest w = tEnd := le_antisymm hleT hrec.1
        have hcap := hrec.2
        rw [heqT, capacityAux_at_prevT tEnd acc' tailRate rest hcons.2] at hcap
        linarith
      refine ⟨le_trans (le_of_lt hlt) hrec.1, ?_⟩
      simp only [hgtT, ↓reduceIte]
      exact hrec.2

/-- Inverse capacity at `0` is `0`. -/
@[simp]
theorem invCapacity_zero (M : MachineProfile) : M.invCapacity 0 = 0 := by
  simp [invCapacity]

/-- Inverse capacity is always nonnegative. -/
theorem invCapacity_nonneg (M : MachineProfile) (w : ℝ) : 0 ≤ M.invCapacity w := by
  by_cases hw : w ≤ 0
  · simp [invCapacity, hw]
  · push Not at hw
    simp only [invCapacity, not_le.2 hw, ↓reduceIte]
    exact (capacityAux_invCapacityAux 0 0 M.tailRate M.segments M.endpoints_strict
      M.rates_pos M.tailRate_pos (le_of_lt hw)).1

/-- Exact right-inverse identity `A_i(A_i⁻¹(w)) = w` for `w ≥ 0`. -/
theorem capacity_invCapacity (M : MachineProfile) {w : ℝ} (hw : 0 ≤ w) :
    M.capacity (M.invCapacity w) = w := by
  rcases eq_or_lt_of_le hw with rfl | hpos
  · simp
  · have h := capacityAux_invCapacityAux 0 0 M.tailRate M.segments M.endpoints_strict
      M.rates_pos M.tailRate_pos (le_of_lt hpos)
    have hinv : M.invCapacity w = invCapacityAux 0 0 M.tailRate M.segments w := by
      simp [invCapacity, not_le.2 hpos]
    rw [hinv, M.capacity_eq_aux h.1, h.2]

/-- Exact left-inverse identity `A_i⁻¹(A_i(t)) = t` for `t ≥ 0`. -/
theorem invCapacity_capacity (M : MachineProfile) {t : ℝ} (ht : 0 ≤ t) :
    M.invCapacity (M.capacity t) = t := by
  have h1 : M.capacity (M.invCapacity (M.capacity t)) = M.capacity t :=
    M.capacity_invCapacity (M.capacity_nonneg t)
  exact M.capacity_strictMonoOn.injOn (M.invCapacity_nonneg _) ht h1

/-- Equivalence `A_i⁻¹(w) ≤ t ↔ w ≤ A_i(t)` for `w ≥ 0` and `t ≥ 0`. -/
theorem invCapacity_le_iff (M : MachineProfile) {w t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) :
    M.invCapacity w ≤ t ↔ w ≤ M.capacity t := by
  constructor
  · intro h
    have hm := M.capacity_mono h
    rwa [M.capacity_invCapacity hw] at hm
  · intro h
    by_contra hlt
    push Not at hlt
    have hs := M.capacity_strictMonoOn ht (M.invCapacity_nonneg w) hlt
    rw [M.capacity_invCapacity hw] at hs
    linarith

/-- Equivalence `t ≤ A_i⁻¹(w) ↔ A_i(t) ≤ w` for `w ≥ 0` and `t ≥ 0`. -/
theorem le_invCapacity_iff (M : MachineProfile) {w t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) :
    t ≤ M.invCapacity w ↔ M.capacity t ≤ w := by
  constructor
  · intro h
    have hm := M.capacity_mono h
    rwa [M.capacity_invCapacity hw] at hm
  · intro h
    by_contra hlt
    push Not at hlt
    have hs := M.capacity_strictMonoOn (M.invCapacity_nonneg w) ht hlt
    rw [M.capacity_invCapacity hw] at hs
    linarith

/-- Inverse capacity is monotone nondecreasing. -/
theorem invCapacity_mono (M : MachineProfile) : Monotone M.invCapacity := by
  intro w₁ w₂ hw
  by_cases h₁ : w₁ ≤ 0
  · simp only [invCapacity, h₁, ↓reduceIte]
    exact M.invCapacity_nonneg w₂
  · push Not at h₁
    rw [M.invCapacity_le_iff (le_of_lt h₁) (M.invCapacity_nonneg w₂),
      M.capacity_invCapacity (le_trans (le_of_lt h₁) hw)]
    exact hw

/-- On a full-capacity machine, `A_i⁻¹(w) = w` for `w ≥ 0`. -/
theorem invCapacity_fullCapacity {w : ℝ} (hw : 0 ≤ w) : fullCapacity.invCapacity w = w := by
  have h := invCapacity_capacity fullCapacity hw
  rwa [capacity_fullCapacity hw] at h

/-- If all sharing ratios on `M` are at least `e₀ > 0`, then `A_i⁻¹(w) ≤ w / e₀` for `w ≥ 0`. -/
theorem HasLowerBound.invCapacity_le_div {M : MachineProfile} {e₀ : ℝ}
    (hM : M.HasLowerBound e₀) (he₀ : 0 < e₀) {w : ℝ} (hw : 0 ≤ w) :
    M.invCapacity w ≤ w / e₀ := by
  rw [M.invCapacity_le_iff hw (div_nonneg hw (le_of_lt he₀))]
  have h := hM.mul_le_capacity (div_nonneg hw (le_of_lt he₀))
  rwa [mul_div_cancel₀ w (ne_of_gt he₀)] at h

/-- Lower bound `w ≤ A_i⁻¹(w)` for `w ≥ 0`, since all sharing ratios are at most `1`. -/
theorem le_invCapacity (M : MachineProfile) {w : ℝ} (hw : 0 ≤ w) : w ≤ M.invCapacity w := by
  rw [M.le_invCapacity_iff hw hw]
  exact M.capacity_le_self hw

/-- If `M` has lower bound `e₀ > 0` and `w ≤ A_i(t) + extra`, then `A_i⁻¹(w) ≤ t + extra / e₀`. -/
theorem HasLowerBound.invCapacity_le_add_div {M : MachineProfile} {e₀ : ℝ}
    (hM : M.HasLowerBound e₀) (he₀ : 0 < e₀) {w t extra : ℝ}
    (hw : 0 ≤ w) (ht : 0 ≤ t) (hextra : 0 ≤ extra) (hbound : w ≤ M.capacity t + extra) :
    M.invCapacity w ≤ t + extra / e₀ := by
  have ht' : 0 ≤ t + extra / e₀ := add_nonneg ht (div_nonneg hextra (le_of_lt he₀))
  rw [M.invCapacity_le_iff hw ht']
  have hsub := hM.mul_sub_le_capacity_sub ht
    (le_add_of_nonneg_right (div_nonneg hextra (le_of_lt he₀)))
  have hsimp : e₀ * (t + extra / e₀ - t) = extra := by
    field_simp [ne_of_gt he₀]
    ring
  linarith

end MachineProfile

/-! ### Parallel machine configuration -/

/-- A parallel machine configuration for `P_m | share, e_{i,k} ≥ e₀ for i ≤ m₁ | C_max`.
Machine information is known beforehand; job streams arrive independently. -/
@[ext]
structure MachineConfig (m : ℕ) where
  /-- Number `m₁` of machines with sharing ratio bounded below by `e₀` (`1 ≤ m₁ ≤ m`). -/
  m₁ : ℕ
  /-- Constant lower bound `e₀ ∈ (0, 1]` on the sharing ratios of the first `m₁` machines. -/
  e₀ : ℝ
  /-- Sharing-ratio profile of each machine `M_i`. -/
  machines : Fin m → MachineProfile
  /-- At least one machine has sharing ratio bounded below by `e₀`. -/
  m₁_pos : 0 < m₁
  /-- `m₁` does not exceed the total number of machines `m`. -/
  m₁_le : m₁ ≤ m
  /-- The lower bound `e₀` is strictly positive. -/
  e₀_pos : 0 < e₀
  /-- The lower bound `e₀` is at most `1`. -/
  e₀_le_one : e₀ ≤ 1
  /-- The first `m₁` machines have all sharing ratios at least `e₀`. -/
  shared_lower_bound : ∀ i : Fin m, i.val < m₁ → (machines i).HasLowerBound e₀

namespace MachineConfig

variable {m : ℕ} (cfg : MachineConfig m)

/-- Every machine configuration has `m > 0`. -/
theorem m_pos (cfg : MachineConfig m) : 0 < m := lt_of_lt_of_le cfg.m₁_pos cfg.m₁_le

/-- `NeZero m` derived from `0 < m₁ ≤ m`. -/
theorem neZero_m (cfg : MachineConfig m) : NeZero m := ⟨Nat.ne_of_gt cfg.m_pos⟩

/-- Total number of finite sharing-ratio intervals `ñ = ∑ i, k_i` across all `m` machines. -/
def totalIntervals : ℕ :=
  ∑ i : Fin m, (cfg.machines i).segments.length

/-- Unfolding identity for `totalIntervals`. -/
theorem totalIntervals_eq :
    cfg.totalIntervals = ∑ i : Fin m, (cfg.machines i).segments.length := by rfl

/-- Total primary-job processing capacity `A(t) = ∑ i, A_i(t)` during `(0, t]`. -/
noncomputable def totalCapacity (t : ℝ) : ℝ :=
  ∑ i : Fin m, (cfg.machines i).capacity t

/-- Unfolding identity for `totalCapacity`. -/
theorem totalCapacity_eq (t : ℝ) :
    cfg.totalCapacity t = ∑ i : Fin m, (cfg.machines i).capacity t := by rfl

/-- Total capacity at time `0` is `0`. -/
@[simp]
theorem totalCapacity_zero : cfg.totalCapacity 0 = 0 := by
  simp [totalCapacity]

/-- Total capacity is always nonnegative. -/
theorem totalCapacity_nonneg (t : ℝ) : 0 ≤ cfg.totalCapacity t :=
  Finset.sum_nonneg fun i _ => (cfg.machines i).capacity_nonneg t

/-- Total capacity is monotone nondecreasing. -/
theorem totalCapacity_mono : Monotone cfg.totalCapacity :=
  fun _ _ h => Finset.sum_le_sum fun i _ => (cfg.machines i).capacity_mono h

/-- Upper bound `A(t) ≤ m * t` for `t ≥ 0`. -/
theorem totalCapacity_le_mul {t : ℝ} (ht : 0 ≤ t) : cfg.totalCapacity t ≤ (m : ℝ) * t := by
  calc cfg.totalCapacity t
      ≤ ∑ _i : Fin m, t := Finset.sum_le_sum fun i _ => (cfg.machines i).capacity_le_self ht
    _ = (m : ℝ) * t := by simp

/-- Lower bound `e₀ * t ≤ A_0(t) ≤ A(t)` for `t ≥ 0`, using machine `0` (since `0 < m₁`). -/
theorem mul_e₀_le_totalCapacity {t : ℝ} (ht : 0 ≤ t) : cfg.e₀ * t ≤ cfg.totalCapacity t := by
  let i0 : Fin m := ⟨0, cfg.m_pos⟩
  have h0 : cfg.e₀ * t ≤ (cfg.machines i0).capacity t :=
    (cfg.shared_lower_bound i0 cfg.m₁_pos).mul_le_capacity ht
  exact h0.trans
    (Finset.single_le_sum (fun i _ => (cfg.machines i).capacity_nonneg t) (mem_univ i0))

end MachineConfig

/-! ### Schedules, makespan, and optimal makespan -/

/-- A valid uninterrupted non-overlapping schedule of `n` primary jobs with processing times `p`
on machine configuration `cfg`. -/
@[ext]
structure ValidSchedule {m n : ℕ} (cfg : MachineConfig m) (p : Fin n → ℝ) where
  /-- Machine assigned to each primary job. -/
  assign : Fin n → Fin m
  /-- Start time of each primary job. -/
  start : Fin n → ℝ
  /-- Completion time `C_j(S)` of each primary job. -/
  finish : Fin n → ℝ
  /-- Every job starts at or after time `0`. -/
  start_nonneg : ∀ j, 0 ≤ start j
  /-- Every job completes at or after its start time. -/
  start_le_finish : ∀ j, start j ≤ finish j
  /-- Capacity allocated to job `j` on its machine during `(start j, finish j]` covers `p j`. -/
  work_done : ∀ j,
    p j ≤ (cfg.machines (assign j)).capacity (finish j) -
      (cfg.machines (assign j)).capacity (start j)
  /-- Distinct jobs assigned to the same machine do not overlap in time. -/
  non_overlapping : ∀ j₁ j₂, j₁ ≠ j₂ → assign j₁ = assign j₂ →
    finish j₁ ≤ start j₂ ∨ finish j₂ ≤ start j₁

namespace ValidSchedule

/-- The makespan `max_{1 ≤ j ≤ n} C_j(S)` of a valid schedule (when `n > 0`). -/
noncomputable def makespan {m n : ℕ} [NeZero n] {cfg : MachineConfig m} {p : Fin n → ℝ}
    (S : ValidSchedule cfg p) : ℝ :=
  univ.sup' univ_nonempty S.finish

/-- Every job completes by the makespan. -/
theorem finish_le_makespan {m n : ℕ} [NeZero n] {cfg : MachineConfig m} {p : Fin n → ℝ}
    (S : ValidSchedule cfg p) (j : Fin n) : S.finish j ≤ S.makespan :=
  le_sup' S.finish (mem_univ j)

/-- The makespan of any valid schedule is nonnegative. -/
theorem makespan_nonneg {m n : ℕ} [NeZero n] {cfg : MachineConfig m} {p : Fin n → ℝ}
    (S : ValidSchedule cfg p) : 0 ≤ S.makespan :=
  (S.start_nonneg ⟨0, NeZero.pos n⟩).trans
    ((S.start_le_finish _).trans (S.finish_le_makespan _))

private theorem sum_monotone_nonoverlapping {α : Type*} {f : ℝ → ℝ} (hf : Monotone f)
    (s e : α → ℝ) {T : ℝ} (h0T : 0 ≤ T)
    (l : List α)
    (hsorted : l.Pairwise (fun a b => e a ≤ s b))
    (hs0 : ∀ a ∈ l, 0 ≤ s a)
    (heT : ∀ a ∈ l, e a ≤ T) :
    (l.map fun a => f (e a) - f (s a)).sum ≤ f T - f 0 := by
  suffices ∀ (lo : ℝ), lo ≤ T → (∀ a ∈ l, lo ≤ s a) →
      (l.map fun a => f (e a) - f (s a)).sum ≤ f T - f lo by
    exact this 0 h0T hs0
  induction l with
  | nil =>
    intro lo hloT _
    simp only [List.map_nil, List.sum_nil]
    linarith [hf hloT]
  | cons a tl ih =>
    intro lo _ hlo
    have hcons := List.pairwise_cons.1 hsorted
    have hlo_a : lo ≤ s a := hlo a (by simp)
    have ha_T : e a ≤ T := heT a (by simp)
    have hle1 : f lo ≤ f (s a) := hf hlo_a
    have hrec := ih hcons.2 (fun x hx => hs0 x (by simp [hx]))
      (fun x hx => heT x (by simp [hx])) (e a) ha_T (fun x hx => hcons.1 x hx)
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- On every machine `i`, the total processing time of jobs assigned to `i` is bounded by
`A_i(S.makespan)`. -/
theorem load_le_capacity_makespan {m n : ℕ} [NeZero n] {cfg : MachineConfig m} {p : Fin n → ℝ}
    (S : ValidSchedule cfg p) (i : Fin m) :
    load p S.assign i ≤ (cfg.machines i).capacity S.makespan := by
  let fiber : Finset (Fin n) := univ.filter (fun j => S.assign j = i)
  have hload : load p S.assign i = ∑ j ∈ fiber, p j :=
    Cslib.Algorithms.Lean.Scheduling.load_def p S.assign i
  rw [hload]
  let key : Fin n → ℝ := fun a => S.start a + S.finish a
  let l : List (Fin n) := fiber.toList.mergeSort (fun a b => decide (key a ≤ key b))
  have hperm : l.Perm fiber.toList := List.mergeSort_perm _ _
  have hnd : l.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList fiber)
  have hmem : ∀ j, j ∈ l ↔ j ∈ fiber := fun j =>
    (hperm.mem_iff).trans Finset.mem_toList
  have hpair_key : l.Pairwise (fun a b => key a ≤ key b) := by
    have hp := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
      (by
        intro a b c hab hbc
        exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (by
        intro a b
        rcases le_total (key a) (key b) with h | h <;> simp [h])
      fiber.toList
    exact hp.imp (by intro a b h; exact of_decide_eq_true h)
  have hpair : l.Pairwise (fun a b => S.finish a ≤ S.start b) := by
    have hnd_pair := List.pairwise_iff_getElem.1 hnd
    have hk_pair := List.pairwise_iff_getElem.1 hpair_key
    refine List.pairwise_iff_getElem.2 fun u v hu hv huv => ?_
    have hne_uv : l[u] ≠ l[v] := hnd_pair u v hu hv huv
    have hk : key l[u] ≤ key l[v] := hk_pair u v hu hv huv
    have ha_i : S.assign l[u] = i := (Finset.mem_filter.1 ((hmem _).1 (List.getElem_mem hu))).2
    have hb_i : S.assign l[v] = i := (Finset.mem_filter.1 ((hmem _).1 (List.getElem_mem hv))).2
    rcases S.non_overlapping l[u] l[v] hne_uv (ha_i.trans hb_i.symm) with h1 | h2
    · exact h1
    · have hle1 := S.start_le_finish l[u]
      have hle2 := S.start_le_finish l[v]
      dsimp only [key] at hk
      linarith
  have hsum_eq : ∑ j ∈ fiber, p j = (l.map p).sum := by
    rw [(hperm.map p).sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum_eq]
  have hwork : (l.map p).sum ≤
      (l.map fun j => (cfg.machines i).capacity (S.finish j) -
        (cfg.machines i).capacity (S.start j)).sum := by
    refine List.sum_le_sum ?_
    intro j hj
    have hj_i : S.assign j = i := (Finset.mem_filter.1 ((hmem j).1 hj)).2
    have hw := S.work_done j
    rwa [hj_i] at hw
  have htele := sum_monotone_nonoverlapping (cfg.machines i).capacity_mono S.start S.finish
    S.makespan_nonneg l hpair (fun j _ => S.start_nonneg j) (fun j _ => S.finish_le_makespan j)
  rw [(cfg.machines i).capacity_zero, sub_zero] at htele
  exact hwork.trans htele

end ValidSchedule

/-- The makespan of assigning jobs `p` to machines according to `σ` and running jobs on each
machine contiguously without idle time: `max_i A_i⁻¹(load p σ i)`. -/
noncomputable def assignmentMakespan {m n : ℕ} (cfg : MachineConfig m) (p : Fin n → ℝ)
    (σ : Fin n → Fin m) : ℝ :=
  have : NeZero m := cfg.neZero_m
  univ.sup' univ_nonempty fun i => (cfg.machines i).invCapacity (load p σ i)

/-- Every machine's inverse-capacity completion time is at most `assignmentMakespan`. -/
theorem invCapacity_load_le_assignmentMakespan {m n : ℕ} (cfg : MachineConfig m) (p : Fin n → ℝ)
    (σ : Fin n → Fin m) (i : Fin m) :
    (cfg.machines i).invCapacity (load p σ i) ≤ assignmentMakespan cfg p σ := by
  have : NeZero m := cfg.neZero_m
  exact le_sup' (fun i => (cfg.machines i).invCapacity (load p σ i)) (mem_univ i)

/-- Characterization of `assignmentMakespan cfg p σ ≤ B`. -/
theorem assignmentMakespan_le_iff {m n : ℕ} (cfg : MachineConfig m) (p : Fin n → ℝ)
    (σ : Fin n → Fin m) {B : ℝ} :
    assignmentMakespan cfg p σ ≤ B ↔
      ∀ i : Fin m, (cfg.machines i).invCapacity (load p σ i) ≤ B := by
  have : NeZero m := cfg.neZero_m
  simp [assignmentMakespan]

/-- `assignmentMakespan` is nonnegative. -/
theorem assignmentMakespan_nonneg {m n : ℕ} (cfg : MachineConfig m) (p : Fin n → ℝ)
    (σ : Fin n → Fin m) : 0 ≤ assignmentMakespan cfg p σ :=
  ((cfg.machines ⟨0, cfg.m_pos⟩).invCapacity_nonneg _).trans
    (invCapacity_load_le_assignmentMakespan cfg p σ ⟨0, cfg.m_pos⟩)

private theorem load_nonneg {m n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (σ : Fin n → Fin m) (i : Fin m) : 0 ≤ load p σ i := by
  rw [Cslib.Algorithms.Lean.Scheduling.load_def]
  exact Finset.sum_nonneg fun j _ => hp j

/-- When all machines have full capacity `1`, `assignmentMakespan` reduces to
`Cslib.Algorithms.Lean.Scheduling.makespan`. -/
theorem assignmentMakespan_eq_identical {m n : ℕ} (cfg : MachineConfig m) (p : Fin n → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hfull : ∀ i, cfg.machines i = MachineProfile.fullCapacity)
    (σ : Fin n → Fin m) :
    let : NeZero m := cfg.neZero_m
    assignmentMakespan cfg p σ = Cslib.Algorithms.Lean.Scheduling.makespan p σ := by
  dsimp only
  have : NeZero m := cfg.neZero_m
  rw [assignmentMakespan, Cslib.Algorithms.Lean.Scheduling.makespan_def]
  refine Finset.sup'_congr univ_nonempty rfl fun i _ => ?_
  rw [hfull i, MachineProfile.invCapacity_fullCapacity (load_nonneg hp σ i)]

private theorem prefixLoad_nonneg {m n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (σ : Fin n → Fin m) (k : ℕ) (i : Fin m) : 0 ≤ prefixLoad p σ k i := by
  rw [Cslib.Algorithms.Lean.Scheduling.prefixLoad_def]
  exact Finset.sum_nonneg fun j _ => hp j

private theorem prefixLoad_add_le_prefixLoad_of_lt {m n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (σ : Fin n → Fin m) {j₁ j₂ : Fin n} (hlt : j₁ < j₂) (heq : σ j₁ = σ j₂) :
    prefixLoad p σ j₁ (σ j₁) + p j₁ ≤ prefixLoad p σ j₂ (σ j₂) := by
  rw [← heq]
  have hsucc : prefixLoad p σ (j₁.val + 1) (σ j₁) = prefixLoad p σ j₁ (σ j₁) + p j₁ := by
    rw [Cslib.Algorithms.Lean.Scheduling.prefixLoad_succ]
    simp
  rw [← hsucc]
  simp only [Cslib.Algorithms.Lean.Scheduling.prefixLoad_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hp _)
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact ⟨lt_of_lt_of_le hk.1 (Nat.succ_le_of_lt hlt), hk.2⟩

private theorem prefixLoad_add_le_load {m n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (σ : Fin n → Fin m) (j : Fin n) :
    prefixLoad p σ j (σ j) + p j ≤ load p σ (σ j) := by
  have hsucc : prefixLoad p σ (j.val + 1) (σ j) = prefixLoad p σ j (σ j) + p j := by
    rw [Cslib.Algorithms.Lean.Scheduling.prefixLoad_succ]
    simp
  rw [← hsucc, ← Cslib.Algorithms.Lean.Scheduling.prefixLoad_of_le p σ le_rfl]
  simp only [Cslib.Algorithms.Lean.Scheduling.prefixLoad_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hp _)
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact ⟨lt_of_lt_of_le hk.1 (Nat.succ_le_of_lt j.isLt), hk.2⟩

/-- Given any machine assignment `σ` and nonnegative processing times `p`, construct the
contiguous non-overlapping `ValidSchedule` executing jobs on each machine in index order. -/
noncomputable def contiguousSchedule {m n : ℕ} (cfg : MachineConfig m) {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) (σ : Fin n → Fin m) : ValidSchedule cfg p where
  assign := σ
  start j := (cfg.machines (σ j)).invCapacity (prefixLoad p σ j (σ j))
  finish j := (cfg.machines (σ j)).invCapacity (prefixLoad p σ j (σ j) + p j)
  start_nonneg j := (cfg.machines (σ j)).invCapacity_nonneg _
  start_le_finish j := (cfg.machines (σ j)).invCapacity_mono (le_add_of_nonneg_right (hp j))
  work_done j := by
    have hnn1 : 0 ≤ prefixLoad p σ j (σ j) := prefixLoad_nonneg hp σ j (σ j)
    have hnn2 : 0 ≤ prefixLoad p σ j (σ j) + p j := add_nonneg hnn1 (hp j)
    rw [(cfg.machines (σ j)).capacity_invCapacity hnn2,
      (cfg.machines (σ j)).capacity_invCapacity hnn1]
    linarith
  non_overlapping j₁ j₂ hne heq := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      have hle := prefixLoad_add_le_prefixLoad_of_lt hp σ hlt heq
      rw [heq]
      exact (cfg.machines (σ j₂)).invCapacity_mono (by simpa [heq] using hle)
    · right
      have hle := prefixLoad_add_le_prefixLoad_of_lt hp σ hgt heq.symm
      rw [← heq]
      exact (cfg.machines (σ j₁)).invCapacity_mono (by simpa [heq] using hle)

/-- The makespan of `contiguousSchedule cfg hp σ` is at most `assignmentMakespan cfg p σ`. -/
theorem makespan_contiguousSchedule_le {m n : ℕ} [NeZero n] (cfg : MachineConfig m) {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) (σ : Fin n → Fin m) :
    (contiguousSchedule cfg hp σ).makespan ≤ assignmentMakespan cfg p σ := by
  refine Finset.sup'_le _ _ fun j _ => ?_
  calc (contiguousSchedule cfg hp σ).finish j
      = (cfg.machines (σ j)).invCapacity (prefixLoad p σ j (σ j) + p j) := rfl
    _ ≤ (cfg.machines (σ j)).invCapacity (load p σ (σ j)) :=
        (cfg.machines (σ j)).invCapacity_mono (prefixLoad_add_le_load hp σ j)
    _ ≤ assignmentMakespan cfg p σ := invCapacity_load_le_assignmentMakespan cfg p σ (σ j)

/-- The makespan of `contiguousSchedule cfg hp σ` equals `assignmentMakespan cfg p σ`. -/
theorem makespan_contiguousSchedule {m n : ℕ} [NeZero n] (cfg : MachineConfig m) {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) (σ : Fin n → Fin m) :
    (contiguousSchedule cfg hp σ).makespan = assignmentMakespan cfg p σ := by
  apply le_antisymm (makespan_contiguousSchedule_le cfg hp σ)
  rw [assignmentMakespan_le_iff]
  intro i
  have hload := (contiguousSchedule cfg hp σ).load_le_capacity_makespan i
  have hnn : 0 ≤ load p σ i := load_nonneg hp σ i
  exact ((cfg.machines i).invCapacity_le_iff hnn
    (contiguousSchedule cfg hp σ).makespan_nonneg).2 hload

/-- The optimal makespan `C_max*` over all assignments (equivalently, all valid schedules) for
jobs `p` on machine configuration `cfg`. -/
noncomputable def optMakespan {m n : ℕ} (cfg : MachineConfig m) (p : Fin n → ℝ) : ℝ :=
  have : NeZero m := cfg.neZero_m
  (univ : Finset (Fin n → Fin m)).inf' univ_nonempty (assignmentMakespan cfg p)

/-- `optMakespan` is bounded above by the makespan of every assignment `σ`. -/
theorem optMakespan_le_assignmentMakespan {m n : ℕ} (cfg : MachineConfig m) (p : Fin n → ℝ)
    (σ : Fin n → Fin m) : optMakespan cfg p ≤ assignmentMakespan cfg p σ := by
  have : NeZero m := cfg.neZero_m
  exact inf'_le (assignmentMakespan cfg p) (mem_univ σ)

/-- There exists an assignment attaining `optMakespan`. -/
theorem exists_assignment_optMakespan {m n : ℕ} (cfg : MachineConfig m) (p : Fin n → ℝ) :
    ∃ σ : Fin n → Fin m, assignmentMakespan cfg p σ = optMakespan cfg p := by
  have : NeZero m := cfg.neZero_m
  obtain ⟨σ, _, hσ⟩ := exists_mem_eq_inf'
    (univ_nonempty (α := Fin n → Fin m)) (assignmentMakespan cfg p)
  exact ⟨σ, hσ.symm⟩

/-- `optMakespan` is a lower bound on the makespan of EVERY valid non-overlapping schedule. -/
theorem optMakespan_le_makespan {m n : ℕ} [NeZero n] (cfg : MachineConfig m) {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) (S : ValidSchedule cfg p) :
    optMakespan cfg p ≤ S.makespan := by
  refine (optMakespan_le_assignmentMakespan cfg p S.assign).trans ?_
  rw [assignmentMakespan_le_iff]
  intro i
  have hnn : 0 ≤ load p S.assign i := load_nonneg hp S.assign i
  exact ((cfg.machines i).invCapacity_le_iff hnn S.makespan_nonneg).2
    (S.load_le_capacity_makespan i)

/-- There exists a valid non-overlapping schedule attaining `optMakespan`. -/
theorem exists_validSchedule_optMakespan {m n : ℕ} [NeZero n] (cfg : MachineConfig m)
    {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) :
    ∃ S : ValidSchedule cfg p, S.makespan = optMakespan cfg p := by
  obtain ⟨σ, hσ⟩ := exists_assignment_optMakespan cfg p
  exact ⟨contiguousSchedule cfg hp σ, (makespan_contiguousSchedule cfg hp σ).trans hσ⟩

/-- `optMakespan` is nonnegative. -/
theorem optMakespan_nonneg {m n : ℕ} (cfg : MachineConfig m) (p : Fin n → ℝ) :
    0 ≤ optMakespan cfg p := by
  obtain ⟨σ, hσ⟩ := exists_assignment_optMakespan cfg p
  rw [← hσ]
  exact assignmentMakespan_nonneg cfg p σ

/-- Total processing time is at most `A(C_max*)`. -/
theorem sum_le_totalCapacity_optMakespan {m n : ℕ} (cfg : MachineConfig m) {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) :
    ∑ j : Fin n, p j ≤ cfg.totalCapacity (optMakespan cfg p) := by
  obtain ⟨σ, hσ⟩ := exists_assignment_optMakespan cfg p
  rw [← Cslib.Algorithms.Lean.Scheduling.sum_load p σ]
  refine Finset.sum_le_sum fun i _ => ?_
  have hnn : 0 ≤ load p σ i := load_nonneg hp σ i
  have hle : (cfg.machines i).invCapacity (load p σ i) ≤ optMakespan cfg p := by
    rw [← hσ]
    exact invCapacity_load_le_assignmentMakespan cfg p σ i
  exact ((cfg.machines i).invCapacity_le_iff hnn (optMakespan_nonneg cfg p)).1 hle

/-- Average-load lower bound: `∑ j, p j ≤ m * C_max*` (i.e. `LB = P / m ≤ C_max*`). -/
theorem sum_le_mul_optMakespan {m n : ℕ} (cfg : MachineConfig m) {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) :
    ∑ j : Fin n, p j ≤ (m : ℝ) * optMakespan cfg p :=
  (sum_le_totalCapacity_optMakespan cfg hp).trans
    (cfg.totalCapacity_le_mul (optMakespan_nonneg cfg p))

/-- Longest-job lower bound: every job's processing time satisfies `p j ≤ C_max*`. -/
theorem proc_le_optMakespan {m n : ℕ} (cfg : MachineConfig m) {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) (j : Fin n) :
    p j ≤ optMakespan cfg p := by
  obtain ⟨σ, hσ⟩ := exists_assignment_optMakespan cfg p
  have hle : p j ≤ load p σ (σ j) := by
    rw [Cslib.Algorithms.Lean.Scheduling.load_def]
    exact Finset.single_le_sum (f := p) (fun k _ => hp k) (by simp)
  have h1 : p j ≤ (cfg.machines (σ j)).invCapacity (load p σ (σ j)) :=
    hle.trans ((cfg.machines (σ j)).le_invCapacity (load_nonneg hp σ (σ j)))
  exact h1.trans (hσ ▸ invCapacity_load_le_assignmentMakespan cfg p σ (σ j))

/-- Upper bound `C_max* ≤ (∑ j, p j) / e₀` (by placing all jobs on machine `0`, since `m₁ ≥ 1`). -/
theorem optMakespan_le_div_e₀ {m n : ℕ} (cfg : MachineConfig m) {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) :
    optMakespan cfg p ≤ (∑ j : Fin n, p j) / cfg.e₀ := by
  let i0 : Fin m := ⟨0, cfg.m_pos⟩
  let σ0 : Fin n → Fin m := fun _ => i0
  refine (optMakespan_le_assignmentMakespan cfg p σ0).trans ?_
  rw [assignmentMakespan_le_iff]
  intro i
  have hP : 0 ≤ ∑ j : Fin n, p j := Finset.sum_nonneg fun j _ => hp j
  by_cases hi : i = i0
  · subst hi
    have hload : load p σ0 i0 = ∑ j : Fin n, p j := by
      simp [Cslib.Algorithms.Lean.Scheduling.load_def, σ0]
    rw [hload]
    exact (cfg.shared_lower_bound i0 cfg.m₁_pos).invCapacity_le_div cfg.e₀_pos hP
  · have hload : load p σ0 i = 0 := by
      simp [Cslib.Algorithms.Lean.Scheduling.load_def, σ0, Ne.symm hi]
    rw [hload, MachineProfile.invCapacity_zero]
    exact div_nonneg hP (le_of_lt cfg.e₀_pos)

/-- When `n > 0` and all processing times are strictly positive, `0 < optMakespan cfg p`. -/
theorem optMakespan_pos {m n : ℕ} [NeZero n] (cfg : MachineConfig m) {p : Fin n → ℝ}
    (hp : ∀ j, 0 < p j) : 0 < optMakespan cfg p :=
  lt_of_lt_of_le (hp ⟨0, NeZero.pos n⟩) (proc_le_optMakespan cfg (fun j => le_of_lt (hp j)) _)

/-! ### Precomputed capacity tables and logarithmic-time binary search (`TimeM ℕ`) -/

/-- One precomputed entry `(t_k, A_i(t_k), e_{k+1})` in a machine's prefix capacity table. -/
@[ext]
structure CapacityEntry where
  /-- Left endpoint `t_k` of the `(k + 1)`-th interval (`t_0 = 0`). -/
  startT : ℝ
  /-- Precomputed cumulative capacity `A_i(t_k)` at `t_k`. -/
  cumCap : ℝ
  /-- Sharing ratio `e_{k+1}` active on `(t_k, t_{k+1}]` (or `(t_r, ∞)` for the last entry). -/
  rate : ℝ

/-- Precomputed prefix capacity table for a single machine `M`, supporting `O(log k_i)` binary
search evaluation of `M.capacity t`. -/
@[ext]
structure CapacityTable where
  /-- Array of length `r + 1` storing `(t_k, A_i(t_k), e_{k+1})` for `0 ≤ k ≤ r`. -/
  entries : Array CapacityEntry

/-- Helper building the list of `CapacityEntry` records in `TimeM ℕ`, charging `1` tick per
segment. -/
noncomputable def buildEntriesAuxT (prevT acc tailRate : ℝ) :
    List (ℝ × ℝ) → TimeM ℕ (List CapacityEntry)
  | [] => ⟨[⟨prevT, acc, tailRate⟩], 1⟩
  | (tEnd, e) :: rest => do
    let tail ← buildEntriesAuxT tEnd (acc + (tEnd - prevT) * e) tailRate rest
    ⟨⟨prevT, acc, e⟩ :: tail, 1⟩

/-- Build the precomputed prefix capacity table for one machine in `TimeM ℕ`. -/
noncomputable def buildCapacityTableT (M : MachineProfile) : TimeM ℕ CapacityTable := do
  let es ← buildEntriesAuxT 0 0 M.tailRate M.segments
  ⟨⟨es.toArray⟩, 1⟩

/-- Precomputed prefix capacity tables for all `m` machines in `MachineConfig m`. -/
noncomputable def buildConfigTablesT {m : ℕ} (cfg : MachineConfig m) :
    TimeM ℕ (Fin m → CapacityTable) :=
  ⟨fun i => (buildCapacityTableT (cfg.machines i)).ret,
    ∑ i : Fin m, (buildCapacityTableT (cfg.machines i)).time⟩

private theorem buildEntriesAuxT_time (prevT acc tailRate : ℝ) (segs : List (ℝ × ℝ)) :
    (buildEntriesAuxT prevT acc tailRate segs).time = segs.length + 1 := by
  induction segs generalizing prevT acc with
  | nil => rfl
  | cons seg rest ih =>
    rcases seg with ⟨tEnd, e⟩
    simp only [buildEntriesAuxT, TimeM.time_bind, List.length_cons]
    rw [ih]

private theorem buildEntriesAuxT_length (prevT acc tailRate : ℝ) (segs : List (ℝ × ℝ)) :
    (buildEntriesAuxT prevT acc tailRate segs).ret.length = segs.length + 1 := by
  induction segs generalizing prevT acc with
  | nil => rfl
  | cons seg rest ih =>
    rcases seg with ⟨tEnd, e⟩
    simp only [buildEntriesAuxT, TimeM.ret_bind, List.length_cons]
    rw [ih]

/-- Time to build a single machine's capacity table is `k_i + 2`. -/
theorem buildCapacityTableT_time (M : MachineProfile) :
    (buildCapacityTableT M).time = M.segments.length + 2 := by
  simp [buildCapacityTableT, buildEntriesAuxT_time]

/-- Time to precompute all `m` machine capacity tables is `ñ + 2m = O(ñ + m)`. -/
theorem buildConfigTablesT_time {m : ℕ} (cfg : MachineConfig m) :
    (buildConfigTablesT cfg).time = cfg.totalIntervals + 2 * m := by
  simp only [buildConfigTablesT, buildCapacityTableT_time, MachineConfig.totalIntervals,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private theorem buildEntriesAuxT_spec (prevT acc tailRate : ℝ) (segs : List (ℝ × ℝ))
    (hchain : List.Pairwise (· < ·) (prevT :: segs.map Prod.fst)) :
    let es := (buildEntriesAuxT prevT acc tailRate segs).ret
    es.length = segs.length + 1 ∧
    (es.map CapacityEntry.startT).Pairwise (· < ·) ∧
    (∀ h0 : 0 < es.length, es[0].startT = prevT) ∧
    (∀ (idx : ℕ) (hidx : idx < es.length) (t : ℝ),
      es[idx].startT ≤ t →
      (∀ hnext : idx + 1 < es.length, t < es[idx + 1].startT) →
      es[idx].cumCap + (t - es[idx].startT) * es[idx].rate =
        MachineProfile.capacityAux prevT acc tailRate segs t) := by
  induction segs generalizing prevT acc with
  | nil =>
    refine ⟨rfl, List.pairwise_singleton _ _, fun _ => rfl, ?_⟩
    intro idx hidx t _ _
    have h0 : idx = 0 := by
      simp only [buildEntriesAuxT, List.length_singleton] at hidx
      omega
    subst h0
    simp [buildEntriesAuxT, MachineProfile.capacityAux]
  | cons seg rest ih =>
    rcases seg with ⟨tEnd, e⟩
    have hcons := List.pairwise_cons.1 hchain
    have hlt : prevT < tEnd := hcons.1 tEnd (by simp)
    have hrec := ih tEnd (acc + (tEnd - prevT) * e) hcons.2
    rcases hrec with ⟨hlen, hpair, hhead, heval⟩
    set tl := (buildEntriesAuxT tEnd (acc + (tEnd - prevT) * e) tailRate rest).ret
    have htl_pos : 0 < tl.length := by omega
    have hhead0 : tl[0].startT = tEnd := hhead htl_pos
    have hcons_ret : (buildEntriesAuxT prevT acc tailRate ((tEnd, e) :: rest)).ret =
        ⟨prevT, acc, e⟩ :: tl := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcons_ret, List.length_cons, hlen, List.length_cons]
    · rw [hcons_ret, List.map_cons, List.pairwise_cons]
      refine ⟨?_, hpair⟩
      intro x hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [List.length_map] at hj
      rw [List.getElem_map]
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [hhead0]; exact hlt
      · have hp := List.pairwise_iff_getElem.1 hpair 0 j
          (by rw [List.length_map]; exact htl_pos) (by rw [List.length_map]; exact hj)
          (Nat.pos_of_ne_zero hj0)
        rw [List.getElem_map, List.getElem_map, hhead0] at hp
        exact lt_trans hlt hp
    · intro _; simp [hcons_ret]
    · intro idx hidx t hge hlt_next
      cases idx with
      | zero =>
        have h1 : 1 < (⟨prevT, acc, e⟩ :: tl).length := by simp [htl_pos]
        have ht_lt : t < tEnd := by
          have := hlt_next (by simpa [hcons_ret] using h1)
          simpa [hcons_ret, hhead0] using this
        simp only [hcons_ret, List.getElem_cons_zero, MachineProfile.capacityAux,
          le_of_lt ht_lt, ↓reduceIte]
      | succ k =>
        have hk : k < tl.length := by simpa [hcons_ret] using hidx
        have hge' : tl[k].startT ≤ t := by simpa [hcons_ret] using hge
        have hlt_next' : ∀ hnext : k + 1 < tl.length, t < tl[k + 1].startT := fun hnext => by
          have := hlt_next (by simpa [hcons_ret] using Nat.succ_lt_succ hnext)
          simpa [hcons_ret] using this
        have htEnd_le : tEnd ≤ tl[k].startT := by
          rcases eq_or_ne k 0 with rfl | hk0
          · rw [hhead0]
          · have hp := List.pairwise_iff_getElem.1 hpair 0 k
              (by rw [List.length_map]; exact htl_pos) (by rw [List.length_map]; exact hk)
              (Nat.pos_of_ne_zero hk0)
            rw [List.getElem_map, List.getElem_map, hhead0] at hp
            exact le_of_lt hp
        have hgt_tEnd : ¬ t ≤ tEnd ∨ t = tEnd := by
          rcases eq_or_lt_of_le (htEnd_le.trans hge') with heq | hgt
          · right; exact heq.symm
          · left; exact not_le.2 hgt
        simp only [hcons_ret, List.getElem_cons_succ, MachineProfile.capacityAux]
        rcases hgt_tEnd with hnotle | rfl
        · simp only [hnotle, ↓reduceIte]
          exact heval k hk t hge' hlt_next'
        · simp only [le_rfl, ↓reduceIte]
          have haux := heval k hk t hge' hlt_next'
          rw [MachineProfile.capacityAux_at_prevT t (acc + (t - prevT) * e)
            tailRate rest hcons.2] at haux
          exact haux

/-- Binary search on `entries[lo..hi]` finding the largest index with `startT ≤ t` in `TimeM ℕ`. -/
noncomputable def binarySearchEntryT (entries : Array CapacityEntry) (t : ℝ)
    (lo hi : ℕ) (hhi : hi < entries.size) : TimeM ℕ ℕ :=
  if h : lo < hi then
    let mid := (lo + hi + 1) / 2
    have hmid_lt : mid < entries.size := by omega
    if entries[mid].startT ≤ t then
      have hdec1 : hi - mid < hi - lo := by omega
      do
        let idx ← binarySearchEntryT entries t mid hi hhi
        ⟨idx, 1⟩
    else
      have hdec2 : (mid - 1) - lo < hi - lo := by omega
      do
        let idx ← binarySearchEntryT entries t lo (mid - 1) (by omega)
        ⟨idx, 1⟩
  else
    ⟨lo, 1⟩
termination_by hi - lo

/-- Evaluate `M.capacity t` using precomputed table `tbl` via binary search in `TimeM ℕ`. -/
noncomputable def evalCapacityBST (tbl : CapacityTable) (t : ℝ) : TimeM ℕ ℝ :=
  if t ≤ 0 then ⟨0, 1⟩
  else if h : 0 < tbl.entries.size then do
    let idx ← binarySearchEntryT tbl.entries t 0 (tbl.entries.size - 1) (by omega)
    if hidx : idx < tbl.entries.size then
      let entry := tbl.entries[idx]
      ⟨entry.cumCap + (t - entry.startT) * entry.rate, 1⟩
    else
      ⟨0, 1⟩
  else ⟨0, 1⟩

private theorem binarySearchEntryT_spec (entries : Array CapacityEntry) (t : ℝ)
    (hmono : ∀ i j (hi : i < entries.size) (hj : j < entries.size),
      i ≤ j → entries[i].startT ≤ entries[j].startT)
    (lo hi : ℕ) (hhi : hi < entries.size) (hlo_hi : lo ≤ hi)
    (hlo : entries[lo].startT ≤ t)
    (hhi_gt : ∀ k (hk : k < entries.size), hi < k → t < entries[k].startT) :
    let r := binarySearchEntryT entries t lo hi hhi
    lo ≤ r.ret ∧ r.ret ≤ hi ∧
    (∃ hidx : r.ret < entries.size,
      entries[r.ret].startT ≤ t ∧
      ∀ hnext : r.ret + 1 < entries.size, t < entries[r.ret + 1].startT) ∧
    r.time ≤ if hi = lo then 1 else Nat.log 2 (hi - lo) + 2 := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    by_cases hlt : lo < hi
    · set mid := (lo + hi + 1) / 2
      have hmid_lt : mid < entries.size := by omega
      have hmid_gt_lo : lo < mid := by omega
      have hmid_le_hi : mid ≤ hi := by omega
      have hhalf1 : hi - mid ≤ d / 2 := by omega
      have hhalf2 : (mid - 1) - lo ≤ d / 2 := by omega
      have hne_d : hi ≠ lo := by omega
      have hlog_step : ∀ d' ≤ d / 2,
          (if d' = 0 then 1 else Nat.log 2 d' + 2) + 1 ≤ Nat.log 2 d + 2 := by
        intro d' hd'
        by_cases hd0 : d' = 0
        · simp [hd0]
        · have hd2 : 2 ≤ d := by omega
          simp only [hd0, ↓reduceIte]
          have h1 : Nat.log 2 d' ≤ Nat.log 2 (d / 2) := Nat.log_mono_right hd'
          have h2 : Nat.log 2 (d / 2) + 1 = Nat.log 2 d := by
            have := Nat.log_of_one_lt_of_le (b := 2) (n := d) (by decide) hd2
            omega
          omega
      by_cases hcmp : entries[mid].startT ≤ t
      · have hr_eq : binarySearchEntryT entries t lo hi hhi =
            (do let idx ← binarySearchEntryT entries t mid hi hhi; ⟨idx, 1⟩) := by
          rw [binarySearchEntryT]
          simp [hlt, mid, hcmp]
        dsimp only
        rw [hr_eq]
        simp only [TimeM.ret_bind, TimeM.time_bind]
        have hrec := ih (hi - mid) (by omega) mid hi hhi hmid_le_hi hcmp hhi_gt rfl
        rcases hrec with ⟨r1, r2, ⟨hidx, hr_le, hr_gt⟩, rtime⟩
        refine ⟨le_trans (le_of_lt hmid_gt_lo) r1, r2, ⟨hidx, hr_le, hr_gt⟩, ?_⟩
        simp only [hne_d, ↓reduceIte]
        have hstep := hlog_step (hi - mid) hhalf1
        by_cases hzm : hi = mid
        · rw [ite_eq_left hzm] at rtime
          have hz0 : hi - mid = 0 := by omega
          rw [ite_eq_left hz0] at hstep
          omega
        · rw [ite_eq_right hzm] at rtime
          have hz0 : hi - mid ≠ 0 := by omega
          rw [ite_eq_right hz0] at hstep
          omega
      · have hr_eq : binarySearchEntryT entries t lo hi hhi =
            (do let idx ← binarySearchEntryT entries t lo (mid - 1) (by omega); ⟨idx, 1⟩) := by
          rw [binarySearchEntryT]
          simp [hlt, mid, hcmp]
        dsimp only
        rw [hr_eq]
        simp only [TimeM.ret_bind, TimeM.time_bind]
        push Not at hcmp
        have hgt_new : ∀ k (hk : k < entries.size), mid - 1 < k → t < entries[k].startT := by
          intro k hk hkm
          have hmk : mid ≤ k := by omega
          exact lt_of_lt_of_le hcmp (hmono mid k hmid_lt hk hmk)
        have hrec := ih ((mid - 1) - lo) (by omega) lo (mid - 1) (by omega) (by omega)
          hlo hgt_new rfl
        rcases hrec with ⟨r1, r2, ⟨hidx, hr_le, hr_gt⟩, rtime⟩
        refine ⟨r1, le_trans r2 (by omega), ⟨hidx, hr_le, hr_gt⟩, ?_⟩
        simp only [hne_d, ↓reduceIte]
        have hstep := hlog_step (mid - 1 - lo) hhalf2
        by_cases hzm : mid - 1 = lo
        · rw [ite_eq_left hzm] at rtime
          have hz0 : mid - 1 - lo = 0 := by omega
          rw [ite_eq_left hz0] at hstep
          omega
        · rw [ite_eq_right hzm] at rtime
          have hz0 : mid - 1 - lo ≠ 0 := by omega
          rw [ite_eq_right hz0] at hstep
          omega
    · have hr_eq : binarySearchEntryT entries t lo hi hhi = ⟨lo, 1⟩ := by
        rw [binarySearchEntryT]
        simp [hlt]
      dsimp only
      rw [hr_eq]
      have heq : lo = hi := by omega
      subst heq
      refine ⟨le_rfl, le_rfl, ⟨hhi, hlo, fun hnext => hhi_gt (lo + 1) hnext (by omega)⟩, ?_⟩
      simp

private theorem evalCapacityBST_spec (M : MachineProfile) (t : ℝ) :
    (evalCapacityBST (buildCapacityTableT M).ret t).ret = M.capacity t ∧
    (evalCapacityBST (buildCapacityTableT M).ret t).time ≤
      Nat.log 2 M.segments.length + 3 := by
  by_cases ht : t ≤ 0
  · simp [evalCapacityBST, ht, MachineProfile.capacity_of_nonpos M ht]
  · push Not at ht
    have hspec := buildEntriesAuxT_spec 0 0 M.tailRate M.segments M.endpoints_strict
    rcases hspec with ⟨hlen, hpair, hhead, heval⟩
    set es := (buildEntriesAuxT 0 0 M.tailRate M.segments).ret
    have htbl : (buildCapacityTableT M).ret = ⟨es.toArray⟩ := rfl
    have hsz : es.toArray.size = M.segments.length + 1 := by
      simp [hlen]
    have hpos : 0 < es.toArray.size := by omega
    have hmono : ∀ i j (hi : i < es.toArray.size) (hj : j < es.toArray.size),
        i ≤ j → es.toArray[i].startT ≤ es.toArray[j].startT := by
      intro i j hi hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hp := List.pairwise_iff_getElem.1 hpair i j
          (by simpa using hi) (by simpa using hj) hlt
        simpa using le_of_lt hp
    have h0 : es.toArray[0].startT ≤ t := by
      have h0' : (es[0]'(by omega)).startT = 0 := hhead (by omega)
      simpa [h0'] using le_of_lt ht
    have hlast : es.toArray.size - 1 < es.toArray.size := by omega
    have hbs := binarySearchEntryT_spec es.toArray t hmono 0 (es.toArray.size - 1)
      hlast (Nat.zero_le _) h0 (fun k hk hgt => by omega)
    rcases hbs with ⟨_, _, ⟨hidx, hge, hlt_next⟩, htime⟩
    rw [htbl, evalCapacityBST]
    simp only [not_le.2 ht, ↓reduceIte, hpos, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind, hidx]
    constructor
    · have hidx' :
          (binarySearchEntryT es.toArray t 0 (es.toArray.size - 1) hlast).ret < es.length := by
        simpa using hidx
      rw [M.capacity_eq_aux (le_of_lt ht)]
      simpa using heval _ hidx' t
        (by simpa using hge)
        (fun hnext => by simpa using hlt_next (by simpa using hnext))
    · have hdiff : es.toArray.size - 1 - 0 = M.segments.length := by omega
      rw [hdiff] at htime
      split_ifs at htime <;> omega

/-- Binary search evaluation on a machine's precomputed table returns exact `M.capacity t`. -/
theorem evalCapacityBST_ret (M : MachineProfile) (t : ℝ) :
    (evalCapacityBST (buildCapacityTableT M).ret t).ret = M.capacity t :=
  (evalCapacityBST_spec M t).1

/-- Binary search evaluation on a machine's precomputed table runs in
`≤ Nat.log 2 k_i + 3 = O(log (k_i + 2))` time. -/
theorem evalCapacityBST_time_le (M : MachineProfile) (t : ℝ) :
    (evalCapacityBST (buildCapacityTableT M).ret t).time ≤
      Nat.log 2 M.segments.length + 3 :=
  (evalCapacityBST_spec M t).2

/-- Evaluate capacities `(A_1(t), ..., A_m(t))` and total capacity `A(t)` across all `m` machines
using the precomputed tables in `TimeM ℕ`. -/
noncomputable def evalAllCapacitiesBST {m : ℕ} (tbls : Fin m → CapacityTable) (t : ℝ) :
    TimeM ℕ ((Fin m → ℝ) × ℝ) :=
  ⟨(fun i => (evalCapacityBST (tbls i) t).ret, ∑ i : Fin m, (evalCapacityBST (tbls i) t).ret),
    (∑ i : Fin m, (evalCapacityBST (tbls i) t).time) + m⟩

/-- `evalAllCapacitiesBST` returns the exact per-machine and total capacities at `t`. -/
theorem evalAllCapacitiesBST_ret {m : ℕ} (cfg : MachineConfig m) (t : ℝ) :
    (evalAllCapacitiesBST (buildConfigTablesT cfg).ret t).ret =
      (fun i => (cfg.machines i).capacity t, cfg.totalCapacity t) := by
  simp only [evalAllCapacitiesBST, buildConfigTablesT, MachineConfig.totalCapacity]
  refine Prod.ext (funext fun i => evalCapacityBST_ret (cfg.machines i) t) ?_
  dsimp only
  exact Finset.sum_congr rfl fun j _ => evalCapacityBST_ret (cfg.machines j) t

/-- `evalAllCapacitiesBST` takes at most `∑ i, (Nat.log 2 k_i + 4)` time. -/
theorem evalAllCapacitiesBST_time_le {m : ℕ} (cfg : MachineConfig m) (t : ℝ) :
    (evalAllCapacitiesBST (buildConfigTablesT cfg).ret t).time ≤
      ∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 4) := by
  simp only [evalAllCapacitiesBST, buildConfigTablesT]
  have hsum : ∑ i : Fin m, (evalCapacityBST (buildCapacityTableT (cfg.machines i)).ret t).time ≤
      ∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 3) :=
    Finset.sum_le_sum fun i _ => evalCapacityBST_time_le (cfg.machines i) t
  have hadd : ∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 4) =
      (∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 3)) + m := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    omega
  omega

end Papers.arxiv_2204_01970
