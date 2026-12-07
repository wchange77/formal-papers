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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2412_14272.SerialQueue

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Broken-Queue Bandwidth Reallocation, Lemma 2, and Appendix A (`arXiv:2412.14272`)

Formalization of single-step Shannon-rate bandwidth reallocation (`Eq. (15)` /
`\label{eq:realloc}`), broken-queue completion invariants, Lemma 2,
Appendix A (`\label{eq:infInequalityM1}`–`\label{eq:infInequalityM}`), and the inner-loop step
`HeurStep` of Algorithm 1 from Nikos G. Evgenidis, Nikos A. Mitsiou, Sotiris A. Tegos, Panagiotis
D. Diamantoulakis, and George K. Karagiannidis, *"Split Learning in Computer Vision for Semantic
Segmentation Delay Minimization"* (`arXiv:2412.14272v1`).

## Main declarations

- **Single-Step Bandwidth Reallocation (`Eq. (15)`)**: `reallocation_unique_exists`,
  `reallocatedMinPredBandwidth`, `reallocatedMinPredBandwidth_spec`, and
  `localTxDelay_lt_reallocation_target`.
- **Reallocation Invariants & Unconditional Improvement**: `breakSet_min_lt_max`,
  `reallocated_serialCompletion_invariants`, and `serialCompletion_reallocated_le`.
- **Lemma 2 Outcomes & Appendix A Trichotomy (`\label{lem:broken}`, `Eqs. (A.1)–(A.2)`)**:
  `reallocatedM1`, `reallocatedM2`, `reallocatedM3`, `reallocatedM4`,
  `lemma2_reallocated_outcomes`, and `lemma2_broken_trichotomy`.
- **Single Inner-Loop Reallocation Step (`Algorithm 1`, lines 5–9)**: `HeurStep`,
  `heurStep_pos_sum_delay`, and `heurStep_exists`.
-/

public section

namespace Papers.arxiv_2412_14272

open Filter Set Real
open scoped Topology

/-! ### Single-Step Bandwidth Reallocation (`Eq. (15)` / `\label{eq:realloc}`) -/

section Reallocation

/-- Existence and uniqueness of $B'_p \in (0, B_p)$ solving `localTxDelay dev l B'_p = target`
(`Eq. (15)` / `\label{eq:realloc}`). -/
theorem reallocation_unique_exists {L : ℕ} (dev : EdgeDevice L) (l : Fin L) {B target : ℝ}
    (hB : 0 < B) (hD : 0 < dev.txDataBits l) (htarget : localTxDelay dev l B < target) :
    ∃! B' ∈ Set.Ioo 0 B, localTxDelay dev l B' = target := by
  have hmem : ∀ᶠ b in 𝓝[>] 0, target < localTxDelay dev l b ∧ b < B :=
    ((tendsto_localTxDelay_nhdsGT_zero dev l hD).eventually (eventually_gt_atTop target)).and
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (eventually_lt_nhds hB))
  obtain ⟨b₀, ⟨hb₀_gt, hb₀_lt⟩, hb₀_pos⟩ := (hmem.and self_mem_nhdsWithin).exists
  obtain ⟨B', hB'mem, hB'eq⟩ := intermediate_value_Icc' hb₀_lt.le
    ((continuousOn_localTxDelay dev l).mono fun _ (hx : _ ∈ Set.Icc b₀ B) ↦
      lt_of_lt_of_le hb₀_pos hx.1) ⟨htarget.le, hb₀_gt.le⟩
  have hB'Ioo : B' ∈ Set.Ioo 0 B :=
    ⟨lt_of_lt_of_le hb₀_pos hB'mem.1, lt_of_le_of_ne hB'mem.2 fun h ↦ htarget.ne (h ▸ hB'eq)⟩
  exact ⟨B', ⟨hB'Ioo, hB'eq⟩, fun _ ⟨hxIoo, hxeq⟩ ↦
    (strictAntiOn_localTxDelay dev l hD).injOn hxIoo.1 hB'Ioo.1 (hxeq.trans hB'eq.symm)⟩

/-- Unique reallocated bandwidth $B'_p \in (0, B_p)$ solving `localTxDelay dev l B'_p = target`. -/
noncomputable def reallocatedMinPredBandwidth {L : ℕ} (dev : EdgeDevice L) (l : Fin L)
    {B target : ℝ} (hB : 0 < B) (hD : 0 < dev.txDataBits l)
    (htarget : localTxDelay dev l B < target) : ℝ :=
  Classical.choose (reallocation_unique_exists dev l hB hD htarget).exists

lemma reallocatedMinPredBandwidth_spec {L : ℕ} (dev : EdgeDevice L) (l : Fin L)
    {B target : ℝ} (hB : 0 < B) (hD : 0 < dev.txDataBits l)
    (htarget : localTxDelay dev l B < target) :
    let B' := reallocatedMinPredBandwidth dev l hB hD htarget
    B' ∈ Set.Ioo 0 B ∧ localTxDelay dev l B' = target :=
  Classical.choose_spec (reallocation_unique_exists dev l hB hD htarget).exists

lemma reallocatedMinPredBandwidth_eq_of {L : ℕ} (dev : EdgeDevice L) (l : Fin L)
    {B target B' : ℝ} (hB : 0 < B) (hD : 0 < dev.txDataBits l)
    (htarget : localTxDelay dev l B < target) (hB'Ioo : B' ∈ Set.Ioo 0 B)
    (hB'eq : localTxDelay dev l B' = target) :
    B' = reallocatedMinPredBandwidth dev l hB hD htarget :=
  (reallocation_unique_exists dev l hB hD htarget).unique ⟨hB'Ioo, hB'eq⟩
    (reallocatedMinPredBandwidth_spec dev l hB hD htarget)

lemma localTxDelay_lt_reallocation_target {K : ℕ} (C F : Fin K → ℝ) (fMax : ℝ)
    {mMin : Fin K} (hmMin : mMin ∈ breakSet C F fMax) :
    let hmpos := pos_of_mem_breakSet hmMin
    let p : Fin K := ⟨mMin.val - 1, by omega⟩
    C p < C mMin - F p / fMax := by
  intro hmpos p
  have hbreak : serialCompletion C F fMax p < C mMin := by
    simpa [p] using ((isQueueBreak_def C F fMax mMin).mp ((mem_breakSet C F fMax mMin).mp hmMin)).2
  linarith [le_serialCompletion_sub C F fMax p]

end Reallocation

/-! ### Reallocation Invariants, Lemma 2 Outcomes, and Appendix A Trichotomy -/

section Lemma2

/-- In a break set of cardinality `≥ 2`, `min' < max'`. -/
lemma breakSet_min_lt_max {K : ℕ} {C F : Fin K → ℝ} {fMax : ℝ}
    (hcard : 2 ≤ (breakSet C F fMax).card) :
    let hne : (breakSet C F fMax).Nonempty := Finset.card_pos.mp (by omega)
    (breakSet C F fMax).min' hne < (breakSet C F fMax).max' hne := by
  intro hne
  refine lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ hne)) fun heq ↦ ?_
  have h1 := (Finset.card_le_card fun k hk ↦ Finset.mem_singleton.mpr (le_antisymm
    (heq ▸ Finset.le_max' _ k hk) (Finset.min'_le _ k hk))).trans (Finset.card_singleton _).le
  omega

/-- Unified invariants of `serialCompletion C' F fMax` and `breakSet C' F fMax` under any
bandwidth reallocation moving delay from `p = mMin - 1` to `mMax = max ℳ`. -/
theorem reallocated_serialCompletion_invariants {K : ℕ} {C C' F : Fin K → ℝ} {fMax : ℝ}
    {mMin mMax p : Fin K} (hne : (breakSet C F fMax).Nonempty)
    (hmMin : mMin = (breakSet C F fMax).min' hne)
    (hmMax : mMax = (breakSet C F fMax).max' hne)
    (hcard : 2 ≤ (breakSet C F fMax).card) (hp : p.val + 1 = mMin.val)
    (hCp : C' p = C mMin - F p / fMax) (hCmMax : C' mMax ≤ C mMax)
    (hCother : ∀ k, k ≠ p → k ≠ mMax → C' k = C k) :
    (∀ k < p, serialCompletion C' F fMax k = serialCompletion C F fMax k ∧
      k ∉ breakSet C' F fMax) ∧
    (serialCompletion C' F fMax p = C mMin ∧ (p ∈ breakSet C' F fMax ↔ 0 < p.val)) ∧
    ((∀ k, mMin ≤ k → k < mMax → serialCompletion C' F fMax k = serialCompletion C F fMax k) ∧
      mMin ∉ breakSet C' F fMax ∧
      (∀ k, mMin < k → k < mMax → (k ∈ breakSet C' F fMax ↔ k ∈ breakSet C F fMax))) ∧
    ((C' mMax < C mMax → serialCompletion C' F fMax mMax < serialCompletion C F fMax mMax) ∧
      ∀ k, mMax ≤ k → serialCompletion C' F fMax k ≤ serialCompletion C F fMax k) := by
  have hm_mem : mMin ∈ breakSet C F fMax := hmMin ▸ Finset.min'_mem _ hne
  have hmMax_mem : mMax ∈ breakSet C F fMax := hmMax ▸ Finset.max'_mem _ hne
  have hm_lt : mMin < mMax := by rw [hmMin, hmMax]; exact breakSet_min_lt_max hcard
  have hp_lt : p < mMin := Fin.lt_def.mpr (by omega)
  have hmpos : 0 < mMin.val := pos_of_mem_breakSet hm_mem
  have hmMax_pos : 0 < mMax.val := pos_of_mem_breakSet hmMax_mem
  have hlt_p : ∀ k < p, serialCompletion C' F fMax k = serialCompletion C F fMax k ∧
      k ∉ breakSet C' F fMax := fun k hkp ↦ by
    have hpref := serialCompletion_eq_of_eq_le (fMax := fMax) (F := F) (F' := F)
      (fun i hi ↦ hCother i (lt_of_le_of_lt hi hkp).ne
        (lt_of_le_of_lt hi (hkp.trans (hp_lt.trans hm_lt))).ne) (fun _ _ ↦ rfl)
    refine ⟨hpref k le_rfl, fun hk' ↦ ?_⟩
    rcases (isQueueBreak_def C' F fMax k).mp ((mem_breakSet C' F fMax k).mp hk') with ⟨hkpos, hlt⟩
    let prev : Fin K := ⟨k.val - 1, by omega⟩
    have hCk := hCother k hkp.ne (hkp.trans (hp_lt.trans hm_lt)).ne
    have hkorig : k ∈ breakSet C F fMax := (mem_breakSet C F fMax k).mpr <|
      (isQueueBreak_def C F fMax k).mpr
        ⟨hkpos, by
          simpa [prev, hpref prev (Fin.le_def.mpr (by dsimp [prev]; omega)), hCk] using hlt⟩
    exact (not_le_of_gt (hkp.trans hp_lt)) (hmMin ▸ Finset.min'_le _ k hkorig)
  have hm_prev : (⟨mMin.val - 1, by omega⟩ : Fin K) = p := Fin.ext (by dsimp; omega)
  have hat_p : serialCompletion C' F fMax p = C mMin ∧ (p ∈ breakSet C' F fMax ↔ 0 < p.val) := by
    rcases Nat.eq_zero_or_pos p.val with hp0 | hppos
    · exact ⟨by rw [serialCompletion_of_val_eq_zero C' F fMax hp0, hCp]; ring,
        fun hp' ↦ absurd hp0 (pos_of_mem_breakSet hp').ne', fun h ↦ by omega⟩
    · let pp : Fin K := ⟨p.val - 1, by omega⟩
      have hpp_eq := (hlt_p pp (Fin.lt_def.mpr (by dsimp [pp]; omega))).1
      have hIp_lt : serialCompletion C F fMax p < C mMin := by
        simpa [hm_prev] using ((isQueueBreak_def _ _ _ _).mp ((mem_breakSet _ _ _ _).mp hm_mem)).2
      have hpp_lt_Cp : serialCompletion C' F fMax pp < C' p := by
        rw [hpp_eq, hCp]; linarith [prev_serialCompletion_le_sub C F fMax hppos]
      have hI : serialCompletion C' F fMax p = C mMin := by
        rw [serialCompletion_of_val_pos C' F fMax hppos]
        change max (serialCompletion C' F fMax pp) (C' p) + F p / fMax = C mMin
        rw [max_eq_right hpp_lt_Cp.le, hCp]; ring
      exact ⟨hI, fun _ ↦ hppos, fun _ ↦ (mem_breakSet C' F fMax p).mpr <|
        (isQueueBreak_def C' F fMax p).mpr ⟨hppos, by simpa [pp] using hpp_lt_Cp⟩⟩
  have hCmMin : C' mMin = C mMin := hCother mMin hp_lt.ne' hm_lt.ne
  have hm_not : mMin ∉ breakSet C' F fMax := fun hm' ↦ by
    have hlt : serialCompletion C' F fMax p < C' mMin := by
      simpa [hm_prev] using ((isQueueBreak_def _ _ _ _).mp ((mem_breakSet _ _ _ _).mp hm')).2
    rw [hat_p.1, hCmMin] at hlt; exact lt_irrefl _ hlt
  have hmid : ∀ k, mMin ≤ k → k < mMax →
      serialCompletion C' F fMax k = serialCompletion C F fMax k := by
    intro k hmk hkm; induction hkval : k.val using Nat.strong_induction_on generalizing k with
    | ind v ih =>
      rcases eq_or_lt_of_le hmk with rfl | hlt_k
      · rw [serialCompletion_of_val_pos C' F fMax hmpos, hm_prev, hat_p.1, hCmMin, max_self,
          serialCompletion_of_mem_breakSet hm_mem]
      · have hkpos : 0 < k.val := lt_of_lt_of_le hmpos (Fin.le_def.mp hmk)
        let prev : Fin K := ⟨k.val - 1, by omega⟩
        have hprev_eq := ih prev.val (by dsimp [prev]; omega) prev
          (Fin.le_def.mpr (by have := Fin.lt_def.mp hlt_k; dsimp [prev]; omega))
          (lt_of_le_of_lt (Fin.le_def.mpr (by dsimp [prev]; omega)) hkm) rfl
        rw [serialCompletion_of_val_pos C' F fMax hkpos,
          serialCompletion_of_val_pos C F fMax hkpos]
        change max (serialCompletion C' F fMax prev) (C' k) + F k / fMax =
          max (serialCompletion C F fMax prev) (C k) + F k / fMax
        rw [hprev_eq, hCother k (hp_lt.trans hlt_k).ne' hkm.ne]
  have hmid_iff : ∀ k, mMin < k → k < mMax →
      (k ∈ breakSet C' F fMax ↔ k ∈ breakSet C F fMax) := fun k hmk hkm ↦ by
    have hkpos : 0 < k.val := lt_of_lt_of_le hmpos (Fin.le_def.mp hmk.le)
    let prev : Fin K := ⟨k.val - 1, by omega⟩
    have hprev_eq := hmid prev
      (Fin.le_def.mpr (by have := Fin.lt_def.mp hmk; dsimp [prev]; omega))
      (lt_of_le_of_lt (Fin.le_def.mpr (by dsimp [prev]; omega)) hkm)
    have hCk := hCother k (hp_lt.trans hmk).ne' hkm.ne
    simp only [mem_breakSet, isQueueBreak_def]
    constructor <;> rintro ⟨_, h⟩ <;> refine ⟨hkpos, ?_⟩
    · change serialCompletion C' F fMax prev < C' k at h; rwa [hprev_eq, hCk] at h
    · change serialCompletion C F fMax prev < C k at h; rwa [← hprev_eq, ← hCk] at h
  let q : Fin K := ⟨mMax.val - 1, by omega⟩
  have hq_eq := hmid q (Fin.le_def.mpr (by have := Fin.lt_def.mp hm_lt; dsimp [q]; omega))
    (Fin.lt_def.mpr (by dsimp [q]; omega))
  have hI_lt : C' mMax < C mMax →
      serialCompletion C' F fMax mMax < serialCompletion C F fMax mMax := fun hlt ↦ by
    have hq_lt : serialCompletion C F fMax q < C mMax := by
      simpa [q] using ((isQueueBreak_def _ _ _ _).mp ((mem_breakSet _ _ _ _).mp hmMax_mem)).2
    rw [serialCompletion_of_val_pos C' F fMax hmMax_pos,
      serialCompletion_of_val_pos C F fMax hmMax_pos]
    change max (serialCompletion C' F fMax q) (C' mMax) + F mMax / fMax <
      max (serialCompletion C F fMax q) (C mMax) + F mMax / fMax
    rw [hq_eq, max_eq_right hq_lt.le]; exact add_lt_add_left (max_lt hq_lt hlt) _
  have hge_le : ∀ k, mMax ≤ k → serialCompletion C' F fMax k ≤ serialCompletion C F fMax k := by
    intro k hmk; induction hkval : k.val using Nat.strong_induction_on generalizing k with
    | ind v ih =>
      rcases eq_or_lt_of_le hmk with rfl | hlt_k
      · rw [serialCompletion_of_val_pos C' F fMax hmMax_pos,
          serialCompletion_of_val_pos C F fMax hmMax_pos]
        change max (serialCompletion C' F fMax q) (C' mMax) + F mMax / fMax ≤
          max (serialCompletion C F fMax q) (C mMax) + F mMax / fMax
        rw [hq_eq]; exact add_le_add_left (max_le_max_left _ hCmMax) _
      · have hkpos : 0 < k.val := lt_of_lt_of_le hmMax_pos (Fin.le_def.mp hmk)
        let prev : Fin K := ⟨k.val - 1, by omega⟩
        have ihp := ih prev.val (by dsimp [prev]; omega) prev
          (Fin.le_def.mpr (by have := Fin.lt_def.mp hlt_k; dsimp [prev]; omega)) rfl
        rw [serialCompletion_of_val_pos C' F fMax hkpos,
          serialCompletion_of_val_pos C F fMax hkpos]
        change max (serialCompletion C' F fMax prev) (C' k) + F k / fMax ≤
          max (serialCompletion C F fMax prev) (C k) + F k / fMax
        rw [hCother k (hp_lt.trans (hm_lt.trans hlt_k)).ne' hlt_k.ne']
        exact add_le_add_left (max_le_max_right (C k) ihp) _
  exact ⟨hlt_p, hat_p, ⟨hmid, hm_not, hmid_iff⟩, ⟨hI_lt, hge_le⟩⟩

/-- **Unconditional Lemma 2 monotone improvement**: any bandwidth
reallocation achieving `C'_p = C_{min ℳ} - F_p / fMax` and `C'_{max ℳ} ≤ C_{max ℳ}` satisfies
`I'_K ≤ I_K`, without boundary or non-cascading assumptions. -/
theorem serialCompletion_reallocated_le {n : ℕ} {C C' F : Fin (n + 1) → ℝ} {fMax : ℝ}
    {mMin mMax p : Fin (n + 1)} (hne : (breakSet C F fMax).Nonempty)
    (hmMin : mMin = (breakSet C F fMax).min' hne)
    (hmMax : mMax = (breakSet C F fMax).max' hne)
    (hcard : 2 ≤ (breakSet C F fMax).card) (hp : p.val + 1 = mMin.val)
    (hCp : C' p = C mMin - F p / fMax) (hCmMax : C' mMax ≤ C mMax)
    (hCother : ∀ k, k ≠ p → k ≠ mMax → C' k = C k) :
    serialCompletion C' F fMax (Fin.last n) ≤ serialCompletion C F fMax (Fin.last n) :=
  (reallocated_serialCompletion_invariants hne hmMin hmMax hcard hp hCp hCmMax hCother).2.2.2.2
    (Fin.last n) (Fin.le_last _)

/-- Candidate break set $\mathcal{M}_1 = (\mathcal{M} \cup \{p\}) \setminus \{\min\mathcal{M},
\max\mathcal{M}\}$ in Lemma 2. -/
def reallocatedM1 {K : ℕ} (ℳ : Finset (Fin K)) (p mMin mMax : Fin K) : Finset (Fin K) :=
  (insert p ℳ) \ {mMin, mMax}

lemma reallocatedM1_def {K : ℕ} (ℳ : Finset (Fin K)) (p mMin mMax : Fin K) :
    reallocatedM1 ℳ p mMin mMax = (insert p ℳ) \ {mMin, mMax} := by rfl

/-- Candidate break set $\mathcal{M}_2 = (\mathcal{M} \cup \{p, \max\mathcal{M} + 1\})
\setminus \{\min\mathcal{M}, \max\mathcal{M}\}$ in Lemma 2. -/
def reallocatedM2 {K : ℕ} (ℳ : Finset (Fin K)) (p mMin mMax mMaxSucc : Fin K) :
    Finset (Fin K) :=
  (insert p (insert mMaxSucc ℳ)) \ {mMin, mMax}

lemma reallocatedM2_def {K : ℕ} (ℳ : Finset (Fin K)) (p mMin mMax mMaxSucc : Fin K) :
    reallocatedM2 ℳ p mMin mMax mMaxSucc = (insert p (insert mMaxSucc ℳ)) \ {mMin, mMax} := by rfl

/-- Candidate break set $\mathcal{M}_3 = (\mathcal{M} \cup \{p, \max\mathcal{M} + 1\})
\setminus \{\min\mathcal{M}\}$ in Lemma 2. -/
def reallocatedM3 {K : ℕ} (ℳ : Finset (Fin K)) (p mMin mMaxSucc : Fin K) : Finset (Fin K) :=
  (insert p (insert mMaxSucc ℳ)) \ {mMin}

lemma reallocatedM3_def {K : ℕ} (ℳ : Finset (Fin K)) (p mMin mMaxSucc : Fin K) :
    reallocatedM3 ℳ p mMin mMaxSucc = (insert p (insert mMaxSucc ℳ)) \ {mMin} := by rfl

/-- Candidate fourth break set $\mathcal{M}_4 = (\mathcal{M} \cup \{p\}) \setminus
\{\min\mathcal{M}\}$, arising when `max ℳ` stays a break and `max ℳ + 1` remains unbroken. -/
def reallocatedM4 {K : ℕ} (ℳ : Finset (Fin K)) (p mMin : Fin K) : Finset (Fin K) :=
  (insert p ℳ) \ {mMin}

lemma reallocatedM4_def {K : ℕ} (ℳ : Finset (Fin K)) (p mMin : Fin K) :
    reallocatedM4 ℳ p mMin = (insert p ℳ) \ {mMin} := by rfl

/-- Exact 4-outcome classification and strict delay improvement under non-boundary,
strict-reduction, and non-cascading hypotheses (`\label{lem:broken}` + Appendix A). -/
theorem lemma2_reallocated_outcomes {n : ℕ} {C C' F : Fin (n + 1) → ℝ} {fMax : ℝ} {M : ℕ}
    {mMin mMax p mMaxSucc : Fin (n + 1)} (hne : (breakSet C F fMax).Nonempty)
    (hbroken : IsBrokenQueue C F fMax M (breakSet C F fMax))
    (hmMin : mMin = (breakSet C F fMax).min' hne)
    (hmMax : mMax = (breakSet C F fMax).max' hne)
    (hcard : 2 ≤ (breakSet C F fMax).card) (hp : p.val + 1 = mMin.val) (hppos : 0 < p.val)
    (hmMaxSucc : mMaxSucc.val = mMax.val + 1)
    (hCp : C' p = C mMin - F p / fMax) (hCmMax : C' mMax < C mMax)
    (hCother : ∀ k, k ≠ p → k ≠ mMax → C' k = C k)
    (hsucc_lt : C mMaxSucc < serialCompletion C F fMax mMax)
    (hnoCascade : ∀ k, mMaxSucc < k → k ∉ breakSet C' F fMax) :
    let ℳ := breakSet C F fMax
    serialCompletion C' F fMax (Fin.last n) < serialCompletion C F fMax (Fin.last n) ∧
      (IsBrokenQueue C' F fMax (M - 1) (reallocatedM1 ℳ p mMin mMax) ∨
        IsBrokenQueue C' F fMax M (reallocatedM2 ℳ p mMin mMax mMaxSucc) ∨
        IsBrokenQueue C' F fMax (M + 1) (reallocatedM3 ℳ p mMin mMaxSucc) ∨
        IsBrokenQueue C' F fMax M (reallocatedM4 ℳ p mMin)) := by
  intro ℳ
  have hinv := reallocated_serialCompletion_invariants hne hmMin hmMax hcard hp hCp
    hCmMax.le hCother
  have hm_lt : mMin < mMax := by rw [hmMin, hmMax]; exact breakSet_min_lt_max hcard
  have hp_lt : p < mMin := Fin.lt_def.mpr (by omega)
  have hms_gt : mMax < mMaxSucc := Fin.lt_def.mpr (by omega)
  have hms_pos : 0 < mMaxSucc.val := by omega
  have hstrict : ∀ k, mMaxSucc ≤ k →
      serialCompletion C' F fMax k < serialCompletion C F fMax k := by
    intro k hmk; induction hkval : k.val using Nat.strong_induction_on generalizing k with
    | ind v ih =>
      rcases eq_or_lt_of_le hmk with rfl | hlt_k
      · rw [serialCompletion_of_val_pos C' F fMax hms_pos,
          serialCompletion_of_val_pos C F fMax hms_pos,
          show (⟨mMaxSucc.val - 1, by omega⟩ : Fin (n + 1)) = mMax from
            Fin.ext (by simp [hmMaxSucc]),
          hCother mMaxSucc (hp_lt.trans (hm_lt.trans hms_gt)).ne' hms_gt.ne']
        exact add_lt_add_left (lt_of_lt_of_le (max_lt (hinv.2.2.2.1 hCmMax) hsucc_lt)
          (le_max_left _ _)) _
      · have hkpos : 0 < k.val := lt_of_lt_of_le hms_pos (Fin.le_def.mp hmk)
        let prev : Fin (n + 1) := ⟨k.val - 1, by omega⟩
        have ihp := ih prev.val (by dsimp [prev]; omega) prev
          (Fin.le_def.mpr (by have := Fin.lt_def.mp hlt_k; dsimp [prev]; omega)) rfl
        have hnb := hnoCascade k hlt_k
        rw [mem_breakSet, isQueueBreak_def] at hnb; push Not at hnb
        have hCk := hCother k (hp_lt.trans (hm_lt.trans (hms_gt.trans hlt_k))).ne'
          (hms_gt.trans hlt_k).ne'
        rw [serialCompletion_of_val_pos C' F fMax hkpos,
          serialCompletion_of_val_pos C F fMax hkpos]
        change max (serialCompletion C' F fMax prev) (C' k) + F k / fMax <
          max (serialCompletion C F fMax prev) (C k) + F k / fMax
        rw [hCk, max_eq_left (by simpa [hCk] using hnb hkpos)]
        exact add_lt_add_left (lt_of_lt_of_le ihp (le_max_left _ _)) _
  refine ⟨hstrict (Fin.last n) (Fin.le_last mMaxSucc), ?_⟩
  have hp_not_ℳ : p ∉ ℳ := fun h ↦ (not_le_of_gt hp_lt) (hmMin ▸ Finset.min'_le _ p h)
  have hms_not_ℳ : mMaxSucc ∉ ℳ := fun h ↦ (not_le_of_gt hms_gt) (hmMax ▸ Finset.le_max' _ _ h)
  have hm_mem : mMin ∈ ℳ := hmMin ▸ Finset.min'_mem _ hne
  have hmMax_mem : mMax ∈ ℳ := hmMax ▸ Finset.max'_mem _ hne
  have hℳ_M : ℳ.card + 1 = M := ((isBrokenQueue_iff C F fMax M ℳ).mp hbroken).2
  have hcardℳ : 2 ≤ ℳ.card := hcard
  have hp_not_ins : p ∉ insert mMaxSucc ℳ := by
    simp [(hp_lt.trans (hm_lt.trans hms_gt)).ne, hp_not_ℳ]
  have hcommon : ∀ k, k ≠ mMax → k ≠ mMaxSucc →
      (k ∈ breakSet C' F fMax ↔ k ∈ (insert p ℳ) \ {mMin, mMax}) := fun k hk1 hk2 ↦ by
    rcases lt_trichotomy k p with hkp | rfl | hpk
    · simp [(hinv.1 k hkp).2, hkp.ne,
        show k ∉ ℳ from fun h ↦ (not_le_of_gt (hkp.trans hp_lt)) (hmMin ▸ Finset.min'_le _ k h)]
    · simp [hinv.2.1.2.mpr hppos, hp_lt.ne, (hp_lt.trans hm_lt).ne]
    · rcases eq_or_ne k mMin with rfl | hkm
      · simp [hinv.2.2.1.2.1]
      · have hm_lt_k : mMin < k := Fin.lt_def.mpr (by
          have := Fin.lt_def.mp hpk
          have : mMin.val ≠ k.val := fun h ↦ hkm (Fin.ext h.symm); omega)
        rcases lt_or_gt_of_ne hk1 with hk_lt_max | hk_gt_max
        · dsimp only [ℳ]; simp [hinv.2.2.1.2.2 k hm_lt_k hk_lt_max, hpk.ne', hkm, hk1]
        · have hk_gt_ms : mMaxSucc < k := Fin.lt_def.mpr (by
            have := Fin.lt_def.mp hk_gt_max
            have : k.val ≠ mMaxSucc.val := fun h ↦ hk2 (Fin.ext h); omega)
          simp [hnoCascade k hk_gt_ms, hpk.ne',
            show k ∉ ℳ from fun h ↦ (not_le_of_gt hk_gt_max) (hmMax ▸ Finset.le_max' _ k h)]
  have hsub2 : {mMin, mMax} ⊆ insert p ℳ := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [hm_mem]
    · rw [Finset.mem_singleton] at hx; subst hx; simp [hmMax_mem]
  have hsub3 : {mMin, mMax} ⊆ insert p (insert mMaxSucc ℳ) := hsub2.trans fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  by_cases hmMax_in : mMax ∈ breakSet C' F fMax <;>
    by_cases hms_in : mMaxSucc ∈ breakSet C' F fMax
  · right; right; left; rw [isBrokenQueue_iff]; refine ⟨?_, ?_⟩
    · ext k; rcases eq_or_ne k mMax with rfl | hk1
      · simp [reallocatedM3_def, hmMax_in, hmMax_mem, hm_lt.ne']
      · rcases eq_or_ne k mMaxSucc with rfl | hk2
        · simp [reallocatedM3_def, hms_in, (hm_lt.trans hms_gt).ne']
        · simpa [reallocatedM3_def, hk1, hk2] using (hcommon k hk1 hk2).symm
    · rw [reallocatedM3_def, Finset.card_sdiff_of_subset (by simp [hm_mem]),
        Finset.card_singleton, Finset.card_insert_of_notMem hp_not_ins,
        Finset.card_insert_of_notMem hms_not_ℳ]; omega
  · right; right; right; rw [isBrokenQueue_iff]; refine ⟨?_, ?_⟩
    · ext k; rcases eq_or_ne k mMax with rfl | hk1
      · simp [reallocatedM4_def, hmMax_in, hmMax_mem, hm_lt.ne']
      · rcases eq_or_ne k mMaxSucc with rfl | hk2
        · simp [reallocatedM4_def, hms_in, hms_not_ℳ, (hp_lt.trans (hm_lt.trans hms_gt)).ne']
        · simpa [reallocatedM4_def, hk1] using (hcommon k hk1 hk2).symm
    · rw [reallocatedM4_def, Finset.card_sdiff_of_subset (by simp [hm_mem]),
        Finset.card_singleton, Finset.card_insert_of_notMem hp_not_ℳ]; omega
  · right; left; rw [isBrokenQueue_iff]; refine ⟨?_, ?_⟩
    · ext k; rcases eq_or_ne k mMax with rfl | hk1
      · simp [reallocatedM2_def, hmMax_in]
      · rcases eq_or_ne k mMaxSucc with rfl | hk2
        · simp [reallocatedM2_def, hms_in, hms_gt.ne', (hm_lt.trans hms_gt).ne']
        · simpa [reallocatedM2_def, hk1, hk2] using (hcommon k hk1 hk2).symm
    · rw [reallocatedM2_def, Finset.card_sdiff_of_subset hsub3, Finset.card_pair hm_lt.ne,
        Finset.card_insert_of_notMem hp_not_ins, Finset.card_insert_of_notMem hms_not_ℳ]; omega
  · left; rw [isBrokenQueue_iff]; refine ⟨?_, ?_⟩
    · ext k; rcases eq_or_ne k mMax with rfl | hk1
      · simp [reallocatedM1_def, hmMax_in]
      · rcases eq_or_ne k mMaxSucc with rfl | hk2
        · simp [reallocatedM1_def, hms_in, hms_not_ℳ, (hp_lt.trans (hm_lt.trans hms_gt)).ne']
        · simpa [reallocatedM1_def, hk1] using (hcommon k hk1 hk2).symm
    · rw [reallocatedM1_def, Finset.card_sdiff_of_subset hsub2, Finset.card_pair hm_lt.ne,
        Finset.card_insert_of_notMem hp_not_ℳ]; omega

/-- **Appendix A Trichotomy (`\label{lem:broken}`, `Eqs. (A.1)–(A.2)`)**: excluding the fourth
outcome, `breakSet C'` falls into `(M-1, ℳ₁)`, `(M, ℳ₂)`, or `(M+1, ℳ₃)` with Appendix A's delay
identities. -/
theorem lemma2_broken_trichotomy {n : ℕ} {C C' F : Fin (n + 1) → ℝ} {fMax : ℝ} {M : ℕ}
    {mMin mMax p mMaxSucc : Fin (n + 1)} (hne : (breakSet C F fMax).Nonempty)
    (hbroken : IsBrokenQueue C F fMax M (breakSet C F fMax))
    (hmMin : mMin = (breakSet C F fMax).min' hne)
    (hmMax : mMax = (breakSet C F fMax).max' hne)
    (hcard : 2 ≤ (breakSet C F fMax).card) (hp : p.val + 1 = mMin.val) (hppos : 0 < p.val)
    (hmMaxSucc : mMaxSucc.val = mMax.val + 1)
    (hCp : C' p = C mMin - F p / fMax) (hCmMax : C' mMax < C mMax)
    (hCother : ∀ k, k ≠ p → k ≠ mMax → C' k = C k)
    (hsucc_lt : C mMaxSucc < serialCompletion C F fMax mMax)
    (hnoCascade : ∀ k, mMaxSucc < k → k ∉ breakSet C' F fMax)
    (hnoFourth : mMax ∉ breakSet C' F fMax ∨ mMaxSucc ∈ breakSet C' F fMax) :
    let ℳ := breakSet C F fMax
    serialCompletion C' F fMax (Fin.last n) < serialCompletion C F fMax (Fin.last n) ∧
      ((IsBrokenQueue C' F fMax (M - 1) (reallocatedM1 ℳ p mMin mMax) ∧
          ∃ h1 : (reallocatedM1 ℳ p mMin mMax).Nonempty,
            serialCompletion C' F fMax (Fin.last n) =
              C' ((reallocatedM1 ℳ p mMin mMax).max' h1) +
                ∑ k ∈ Finset.Ici ((reallocatedM1 ℳ p mMin mMax).max' h1), F k / fMax) ∨
        (IsBrokenQueue C' F fMax M (reallocatedM2 ℳ p mMin mMax mMaxSucc) ∧
          serialCompletion C' F fMax (Fin.last n) =
            C mMaxSucc + ∑ k ∈ Finset.Ici mMaxSucc, F k / fMax) ∨
        (IsBrokenQueue C' F fMax (M + 1) (reallocatedM3 ℳ p mMin mMaxSucc) ∧
          serialCompletion C' F fMax (Fin.last n) =
            C mMaxSucc + ∑ k ∈ Finset.Ici mMaxSucc, F k / fMax)) := by
  intro ℳ
  obtain ⟨hlast_lt, hcases⟩ := lemma2_reallocated_outcomes hne hbroken hmMin hmMax hcard hp
    hppos hmMaxSucc hCp hCmMax hCother hsucc_lt hnoCascade
  refine ⟨hlast_lt, ?_⟩
  have hm_lt : mMin < mMax := by rw [hmMin, hmMax]; exact breakSet_min_lt_max hcard
  have hp_lt : p < mMin := Fin.lt_def.mpr (by omega)
  have hms_gt : mMax < mMaxSucc := Fin.lt_def.mpr (by omega)
  have hform_ms : ∀ S : Finset (Fin (n + 1)), S = breakSet C' F fMax → mMaxSucc ∈ S →
      (∀ x ∈ S, x = p ∨ x = mMaxSucc ∨ x ∈ ℳ) →
      serialCompletion C' F fMax (Fin.last n) =
        C mMaxSucc + ∑ k ∈ Finset.Ici mMaxSucc, F k / fMax := fun S hS hmS hsub ↦ by
    have hne' : (breakSet C' F fMax).Nonempty := ⟨mMaxSucc, hS ▸ hmS⟩
    have hmax : (breakSet C' F fMax).max' hne' = mMaxSucc :=
      le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ by
        rcases hsub x (hS ▸ hx) with rfl | rfl | hxℳ
        · exact (hp_lt.trans (hm_lt.trans hms_gt)).le
        · exact le_rfl
        · exact (hmMax ▸ Finset.le_max' _ x hxℳ).trans hms_gt.le) (Finset.le_max' _ _ (hS ▸ hmS))
    have hform := serialCompletion_last_of_nonempty_breakSet C' F fMax hne'
    dsimp only at hform
    rwa [hmax, hCother mMaxSucc (hp_lt.trans (hm_lt.trans hms_gt)).ne' hms_gt.ne'] at hform
  rcases hcases with h1 | h2 | h3 | h4
  · left
    have h1ne : (reallocatedM1 ℳ p mMin mMax).Nonempty :=
      ⟨p, by simp [reallocatedM1_def, hp_lt.ne, (hp_lt.trans hm_lt).ne]⟩
    have hset : reallocatedM1 ℳ p mMin mMax = breakSet C' F fMax :=
      ((isBrokenQueue_iff _ _ _ _ _).mp h1).1
    have hform := serialCompletion_last_of_nonempty_breakSet C' F fMax (hset ▸ h1ne)
    exact ⟨h1, h1ne, by simpa [hset] using hform⟩
  · right; left; refine ⟨h2, hform_ms _ ((isBrokenQueue_iff _ _ _ _ _).mp h2).1
      (by simp [reallocatedM2_def, hms_gt.ne', (hm_lt.trans hms_gt).ne'])
      fun x hx ↦ by
        rw [reallocatedM2_def, Finset.mem_sdiff] at hx; simpa only [Finset.mem_insert] using hx.1⟩
  · right; right; refine ⟨h3, hform_ms _ ((isBrokenQueue_iff _ _ _ _ _).mp h3).1
      (by simp [reallocatedM3_def, (hm_lt.trans hms_gt).ne'])
      fun x hx ↦ by
        rw [reallocatedM3_def, Finset.mem_sdiff] at hx; simpa only [Finset.mem_insert] using hx.1⟩
  · have hset4 : reallocatedM4 ℳ p mMin = breakSet C' F fMax :=
      ((isBrokenQueue_iff _ _ _ _ _).mp h4).1
    have hmMax_mem : mMax ∈ ℳ := hmMax ▸ Finset.max'_mem _ hne
    have hm_in : mMax ∈ breakSet C' F fMax := by
      rw [← hset4]; simp [reallocatedM4_def, hmMax_mem, hm_lt.ne']
    have hms_not : mMaxSucc ∉ breakSet C' F fMax := by
      rw [← hset4]; simp [reallocatedM4_def, (hp_lt.trans (hm_lt.trans hms_gt)).ne',
        show mMaxSucc ∉ ℳ from fun h ↦ (not_le_of_gt hms_gt) (hmMax ▸ Finset.le_max' _ _ h)]
    exact absurd hnoFourth (by simp [hm_in, hms_not])

end Lemma2

/-! ### Single Inner-Loop Reallocation Step (`HeurStep`, `Algorithm 1`, Lines 5–9) -/

section HeurStep

/-- Single inner-loop step of `Algorithm 1` (`\label{alg:heuristicAlgo}`, lines 5–9) with
break-count guard `threshold < |ℳ|`. -/
def HeurStep {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L) (cut : Fin (n + 1) → Fin L)
    (fMax : ℝ) (threshold : ℕ) (B B' : Fin (n + 1) → ℝ) : Prop :=
  let C := fun k ↦ localTxDelay (devices k) (cut k) (B k)
  let F := fun k ↦ serverWorkload (devices k) (cut k)
  let ℳ := breakSet C F fMax
  (∀ k, 0 < B k) ∧ 1 ≤ threshold ∧ threshold < ℳ.card ∧
    ∃ (hne : ℳ.Nonempty) (p : Fin (n + 1)),
      let mMin := ℳ.min' hne
      let mMax := ℳ.max' hne
      p.val + 1 = mMin.val ∧ B' p ∈ Set.Ioo 0 (B p) ∧
        localTxDelay (devices p) (cut p) (B' p) = C mMin - F p / fMax ∧
        B' mMax = B mMax + (B p - B' p) ∧ ∀ k, k ≠ p → k ≠ mMax → B' k = B k

lemma heurStep_def {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L)
    (cut : Fin (n + 1) → Fin L) (fMax : ℝ) (threshold : ℕ) (B B' : Fin (n + 1) → ℝ) :
    HeurStep devices cut fMax threshold B B' =
      (let C := fun k ↦ localTxDelay (devices k) (cut k) (B k)
       let F := fun k ↦ serverWorkload (devices k) (cut k)
       let ℳ := breakSet C F fMax
       (∀ k, 0 < B k) ∧ 1 ≤ threshold ∧ threshold < ℳ.card ∧
         ∃ (hne : ℳ.Nonempty) (p : Fin (n + 1)),
           let mMin := ℳ.min' hne
           let mMax := ℳ.max' hne
           p.val + 1 = mMin.val ∧ B' p ∈ Set.Ioo 0 (B p) ∧
             localTxDelay (devices p) (cut p) (B' p) = C mMin - F p / fMax ∧
             B' mMax = B mMax + (B p - B' p) ∧ ∀ k, k ≠ p → k ≠ mMax → B' k = B k) := by rfl

/-- Positivity, bandwidth conservation, and monotone queue-delay improvement of `HeurStep`. -/
theorem heurStep_pos_sum_delay {n L : ℕ} {devices : Fin (n + 1) → EdgeDevice L}
    {cut : Fin (n + 1) → Fin L} {fMax : ℝ} {threshold : ℕ} {B B' : Fin (n + 1) → ℝ}
    (h : HeurStep devices cut fMax threshold B B') :
    let C := fun k ↦ localTxDelay (devices k) (cut k) (B k)
    let C' := fun k ↦ localTxDelay (devices k) (cut k) (B' k)
    let F := fun k ↦ serverWorkload (devices k) (cut k)
    (∀ k, 0 < B' k) ∧ (∑ k, B' k = ∑ k, B k) ∧
      serialCompletion C' F fMax (Fin.last n) ≤ serialCompletion C F fMax (Fin.last n) := by
  intro C C' F
  rw [heurStep_def] at h
  rcases h with ⟨hB, hthr, hcard_gt, hne, p, hp, hBp, hCp, hBmMax, hBother⟩
  have hcard : 2 ≤ (breakSet C F fMax).card := by dsimp only [C, F] at hcard_gt ⊢; omega
  let mMin := (breakSet C F fMax).min' hne
  let mMax := (breakSet C F fMax).max' hne
  have hm_lt : mMin < mMax := breakSet_min_lt_max hcard
  have hp_lt : p < mMin := Fin.lt_def.mpr (by dsimp only [mMin, C, F] at hp ⊢; omega)
  have hpm : p ≠ mMax := (hp_lt.trans hm_lt).ne
  have hB'pos : ∀ k, 0 < B' k := fun k ↦ by
    rcases eq_or_ne k p with rfl | hkp
    · exact hBp.1
    · rcases eq_or_ne k mMax with rfl | hkm
      · linarith [hB mMax, hBp.2]
      · rw [hBother k hkp hkm]; exact hB k
  have hsum : ∑ k, B' k = ∑ k, B k := by
    have h1 := Finset.add_sum_erase Finset.univ B' (Finset.mem_univ p)
    have h2 := Finset.add_sum_erase (Finset.univ.erase p) B'
      (Finset.mem_erase.mpr ⟨hpm.symm, Finset.mem_univ mMax⟩)
    have h3 := Finset.add_sum_erase Finset.univ B (Finset.mem_univ p)
    have h4 := Finset.add_sum_erase (Finset.univ.erase p) B
      (Finset.mem_erase.mpr ⟨hpm.symm, Finset.mem_univ mMax⟩)
    have hrest : ∑ k ∈ (Finset.univ.erase p).erase mMax, B' k =
        ∑ k ∈ (Finset.univ.erase p).erase mMax, B k :=
      Finset.sum_congr rfl fun k hk ↦
        hBother k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
          (Finset.ne_of_mem_erase hk)
    linarith
  have hCmMax : C' mMax ≤ C mMax :=
    antitoneOn_localTxDelay (devices mMax) (cut mMax) (hB mMax) (hB'pos mMax)
      (by linarith [hBp.2])
  exact ⟨hB'pos, hsum, serialCompletion_reallocated_le hne rfl rfl hcard hp hCp hCmMax
    fun k h1 h2 ↦ by dsimp only [C', C]; rw [hBother k h1 h2]⟩

/-- Whenever `threshold < |ℳ|` and every device has positive `txDataBits` at `cut`, a valid
`HeurStep` bandwidth reallocation exists via `reallocatedMinPredBandwidth`. -/
theorem heurStep_exists {n L : ℕ} (devices : Fin (n + 1) → EdgeDevice L)
    (cut : Fin (n + 1) → Fin L) (fMax : ℝ) {threshold : ℕ} (hthr : 1 ≤ threshold)
    (hD : ∀ k, 0 < (devices k).txDataBits (cut k)) {B : Fin (n + 1) → ℝ} (hB : ∀ k, 0 < B k)
    (hgt : threshold < (breakSet (fun k ↦ localTxDelay (devices k) (cut k) (B k))
      (fun k ↦ serverWorkload (devices k) (cut k)) fMax).card) :
    ∃ B', HeurStep devices cut fMax threshold B B' := by
  let C := fun k ↦ localTxDelay (devices k) (cut k) (B k)
  let F := fun k ↦ serverWorkload (devices k) (cut k)
  let ℳ := breakSet C F fMax
  have hgt' : threshold < ℳ.card := hgt
  have hc : 2 ≤ ℳ.card := by omega
  have hne : ℳ.Nonempty := Finset.card_pos.mp (by omega)
  let mMin := ℳ.min' hne
  let mMax := ℳ.max' hne
  have hmpos := pos_of_mem_breakSet (Finset.min'_mem _ hne)
  let p : Fin (n + 1) := ⟨mMin.val - 1, by omega⟩
  have htgt := localTxDelay_lt_reallocation_target C F fMax (Finset.min'_mem _ hne)
  dsimp only at htgt
  let Bp' := reallocatedMinPredBandwidth (devices p) (cut p) (hB p) (hD p) htgt
  have hspec := reallocatedMinPredBandwidth_spec (devices p) (cut p) (hB p) (hD p) htgt
  let B' : Fin (n + 1) → ℝ := fun k ↦
    if k = p then Bp' else if k = mMax then B mMax + (B p - Bp') else B k
  have hp_lt_min : p < mMin := Fin.lt_def.mpr (by change mMin.val - 1 < mMin.val; omega)
  have hp_lt_max : p < mMax := hp_lt_min.trans (breakSet_min_lt_max hc)
  refine ⟨B', ?_⟩
  rw [heurStep_def]
  refine ⟨hB, hthr, hgt, hne, p, by change mMin.val - 1 + 1 = mMin.val; omega, ?_, ?_, ?_, ?_⟩
  · dsimp only [B']; rw [ite_eq_left rfl]; exact hspec.1
  · dsimp only [B']; rw [ite_eq_left rfl]; exact hspec.2
  · dsimp only [B']; rw [ite_eq_right hp_lt_max.ne', ite_eq_left rfl, ite_eq_left rfl]
  · intro k hk1 hk2; dsimp only [B']; rw [ite_eq_right hk1, ite_eq_right hk2]

end HeurStep

end Papers.arxiv_2412_14272
