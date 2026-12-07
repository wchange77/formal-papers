module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Jaillet, Jiashuo Jiang, Konstantina
   Mellou, Marco Molinaro, Chara Podimata, Zijie Zhou, "Online Scheduling for LLM Inference with
   KV Cache Constraints", arXiv:2502.07115 (v1), https://arxiv.org/abs/2502.07115v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07115.Defs
public import Papers.arxiv_2502_07115.LowerBoundAndComplexity
public import Papers.arxiv_2502_07115.LPLowerBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound on Total Latency of `MC-SF` via Dyadic Bucket Decomposition

Formalization of the dyadic bucket decomposition, peak-to-volume inequality (`claim:vol-around`,
`claim:vol-around2`), per-bucket active span bound (`lemma:UBo`, `lemma:UBo2`), and total
end-to-end latency upper bound (`lemma:UBAlg`, `lemma:UBAlg2`) for Algorithm 1 (`MC-SF`) in
`arXiv:2502.07115v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_07115.predBucket`, `Papers.arxiv_2502_07115.bucketVolumeOver`,
  `Papers.arxiv_2502_07115.peakMemOver`.
- `Papers.arxiv_2502_07115.claim_vol_around_robust`,
  `Papers.arxiv_2502_07115.claim_vol_around_exact` (`claim:vol-around2`, `claim:vol-around`).
- `Papers.arxiv_2502_07115.mcsf_bucket_span_bound_robust`,
  `Papers.arxiv_2502_07115.mcsf_bucket_span_bound_exact` (`lemma:UBo2`, `lemma:UBo`).
- `Papers.arxiv_2502_07115.mcsf_totalLatency_upper_bound_robust`,
  `Papers.arxiv_2502_07115.mcsf_totalLatency_upper_bound_exact` (`lemma:UBAlg2`, `lemma:UBAlg`).

## Source correspondence

Corresponds to `Stochastic2.tex` (lines 110–195) and
`robustUBApp.tex` (lines 12–98).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_07115

open scoped Papers.arxiv_2502_07115 Papers.arxiv_2502_07115.KVSchedule

/-! ### Dyadic Predicted Output Buckets and Interval Volume -/

section BucketDefs
variable {ι : Type*}

/-- Dyadic bucket `Ũ_ℓ` of requests whose predicted output length lies in `[2^ℓ, 2^(ℓ+1) - 1]`. -/
@[expose] def predBucket [Fintype ι] (predOut : ι → ℕ) (ℓ : ℕ) : Finset ι :=
  Finset.univ.filter (fun i ↦ 2 ^ ℓ ≤ predOut i ∧ predOut i ≤ 2 ^ (ℓ + 1) - 1)

lemma predBucket_def [Fintype ι] (predOut : ι → ℕ) (ℓ : ℕ) :
    predBucket predOut ℓ =
      Finset.univ.filter (fun i ↦ 2 ^ ℓ ≤ predOut i ∧ predOut i ≤ 2 ^ (ℓ + 1) - 1) := rfl

@[simp, grind =]
lemma mem_predBucket [Fintype ι] (predOut : ι → ℕ) (ℓ : ℕ) (i : ι) :
    i ∈ predBucket predOut ℓ ↔ 2 ^ ℓ ≤ predOut i ∧ predOut i ≤ 2 ^ (ℓ + 1) - 1 := by
  simp [predBucket]

/-- Total actual KV-cache memory occupied by requests in `predBucket predOut ℓ` across all
discrete time steps `t ∈ I` (`vol_ℓ(I)`). -/
@[expose] def bucketVolumeOver [Fintype ι] (req : ι → KVRequest) (predOut : ι → ℕ)
    (sched : KVSchedule ι) (ℓ : ℕ) (I : Finset ℕ) : ℕ :=
  ∑ t ∈ I, ∑ i ∈ predBucket predOut ℓ,
    if sched.isActiveAt req i t then (req i).promptSize + (t - sched.start i) else 0

lemma bucketVolumeOver_def [Fintype ι] (req : ι → KVRequest) (predOut : ι → ℕ)
    (sched : KVSchedule ι) (ℓ : ℕ) (I : Finset ℕ) :
    bucketVolumeOver req predOut sched ℓ I =
      ∑ t ∈ I, ∑ i ∈ predBucket predOut ℓ,
        if sched.isActiveAt req i t then (req i).promptSize + (t - sched.start i) else 0 := rfl

/-- Peak actual KV-cache memory usage of schedule `sched` over time set `I` (`peak(I)`). -/
@[expose] def peakMemOver [Fintype ι] (req : ι → KVRequest) (sched : KVSchedule ι)
    (I : Finset ℕ) : ℕ :=
  I.sup (fun t ↦ sched.memUsageAt req t)

lemma peakMemOver_def [Fintype ι] (req : ι → KVRequest) (sched : KVSchedule ι)
    (I : Finset ℕ) :
    peakMemOver req sched I = I.sup (fun t ↦ sched.memUsageAt req t) := rfl

/-- Earliest start round among requests in `predBucket predOut ℓ`. -/
@[expose] def bucketFirstStart [Fintype ι] (predOut : ι → ℕ) (sched : KVSchedule ι)
    (ℓ : ℕ) (hne : (predBucket predOut ℓ).Nonempty) : ℕ :=
  (predBucket predOut ℓ).inf' hne (fun i ↦ sched.start i)

/-- Latest start round among requests in `predBucket predOut ℓ`. -/
@[expose] def bucketLastStart [Fintype ι] (predOut : ι → ℕ) (sched : KVSchedule ι)
    (ℓ : ℕ) (hne : (predBucket predOut ℓ).Nonempty) : ℕ :=
  (predBucket predOut ℓ).sup' hne (fun i ↦ sched.start i)

/-- Latest completion step (last active step) among requests in `predBucket predOut ℓ`. -/
@[expose] def bucketLastActive [Fintype ι] (req : ι → KVRequest) (predOut : ι → ℕ)
    (sched : KVSchedule ι) (ℓ : ℕ) (hne : (predBucket predOut ℓ).Nonempty) : ℕ :=
  (predBucket predOut ℓ).sup' hne (fun i ↦ sched.completion req i)

private lemma bucketFirstStart_le [Fintype ι] {predOut : ι → ℕ} {sched : KVSchedule ι}
    {ℓ : ℕ} (hne : (predBucket predOut ℓ).Nonempty) {i : ι} (hi : i ∈ predBucket predOut ℓ) :
    bucketFirstStart predOut sched ℓ hne ≤ sched.start i :=
  Finset.inf'_le (fun j ↦ sched.start j) hi

private lemma exists_mem_predBucket_start_eq_first [Fintype ι] {predOut : ι → ℕ}
    {sched : KVSchedule ι} {ℓ : ℕ} (hne : (predBucket predOut ℓ).Nonempty) :
    ∃ i ∈ predBucket predOut ℓ, sched.start i = bucketFirstStart predOut sched ℓ hne := by
  obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ sched.start j)
  exact ⟨i, hi, hEq.symm⟩

private lemma le_bucketLastStart [Fintype ι] {predOut : ι → ℕ} {sched : KVSchedule ι}
    {ℓ : ℕ} (hne : (predBucket predOut ℓ).Nonempty) {i : ι} (hi : i ∈ predBucket predOut ℓ) :
    sched.start i ≤ bucketLastStart predOut sched ℓ hne :=
  Finset.le_sup' (fun j ↦ sched.start j) hi

private lemma exists_mem_predBucket_start_eq_last [Fintype ι] {predOut : ι → ℕ}
    {sched : KVSchedule ι} {ℓ : ℕ} (hne : (predBucket predOut ℓ).Nonempty) :
    ∃ i ∈ predBucket predOut ℓ, sched.start i = bucketLastStart predOut sched ℓ hne := by
  obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ sched.start j)
  exact ⟨i, hi, hEq.symm⟩

private lemma bucketFirstStart_le_bucketLastStart [Fintype ι] {predOut : ι → ℕ}
    {sched : KVSchedule ι} {ℓ : ℕ} (hne : (predBucket predOut ℓ).Nonempty) :
    bucketFirstStart predOut sched ℓ hne ≤ bucketLastStart predOut sched ℓ hne := by
  have ⟨i, hi⟩ := hne
  exact le_trans (bucketFirstStart_le hne hi) (le_bucketLastStart hne hi)

private lemma bucketLastActive_le_bucketLastStart_add [Fintype ι] {req : ι → KVRequest}
    {predOut : ι → ℕ} {sched : KVSchedule ι} {ℓ : ℕ} (hne : (predBucket predOut ℓ).Nonempty)
    (hpred : ∀ i : ι, (req i).outputLen ≤ predOut i) :
    bucketLastActive req predOut sched ℓ hne ≤
      bucketLastStart predOut sched ℓ hne + (2 ^ (ℓ + 1) - 1) := by
  refine Finset.sup'_le hne _ (fun i hi ↦ ?_)
  have hst := le_bucketLastStart (sched := sched) hne hi
  have ho := hpred i
  have hbu := ((mem_predBucket predOut ℓ i).mp hi).2
  rw [KVSchedule.completion_apply]; omega

private lemma dyadic_upper_pos (ℓ : ℕ) : 1 ≤ 2 ^ (ℓ + 1) - 1 := by
  have h : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have h2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := pow_succ' 2 ℓ
  omega

private lemma dyadic_upper_le_two_mul_lower (ℓ : ℕ) : 2 ^ (ℓ + 1) - 1 ≤ 2 * 2 ^ ℓ := by
  have h2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := pow_succ' 2 ℓ
  omega

private lemma exists_dyadic_bucket {o : ℕ} (ho : 1 ≤ o) :
    ∃ ℓ : ℕ, 2 ^ ℓ ≤ o ∧ o ≤ 2 ^ (ℓ + 1) - 1 := by
  induction o using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨0, by norm_num, by norm_num⟩
    · obtain ⟨ℓ', hlo, hhi⟩ := ih (n / 2) (by omega) (by omega)
      have h1 : 2 ^ (ℓ' + 1) = 2 * 2 ^ ℓ' := pow_succ' 2 ℓ'
      have h2 : 2 ^ (ℓ' + 1 + 1) = 2 * 2 ^ (ℓ' + 1) := pow_succ' 2 (ℓ' + 1)
      exact ⟨ℓ' + 1, by omega, by omega⟩

private lemma dyadic_Icc_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint fun ℓ : ℕ ↦ Finset.Icc (2 ^ ℓ) (2 ^ (ℓ + 1) - 1)) := by
  intro a b hab
  change Disjoint (Finset.Icc (2 ^ a) (2 ^ (a + 1) - 1)) (Finset.Icc (2 ^ b) (2 ^ (b + 1) - 1))
  rw [Finset.disjoint_left]
  intro x hxa hxb
  rw [Finset.mem_Icc] at hxa hxb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have ha1 : 2 ^ (a + 1) = 2 * 2 ^ a := pow_succ' 2 a
    have ha0 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hb1 : 2 ^ (b + 1) = 2 * 2 ^ b := pow_succ' 2 b
    have hb0 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private lemma memVolume_dyadic_upper_le_four_mul {s ℓ o : ℕ} (hlo : 2 ^ ℓ ≤ o) :
    memVolume s (2 ^ (ℓ + 1) - 1) ≤ 4 * memVolume s o :=
  memVolume_le_four_mul_of_le_two_mul (le_trans (dyadic_upper_le_two_mul_lower ℓ) (by omega))

private lemma memVolume_dyadic_upper_le_four_sq_mul {s ℓ o_true o_pred : ℕ} {α : ℝ}
    (ho : 1 ≤ o_true) (hpred : (o_pred : ℝ) ≤ α * (o_true : ℝ)) (hα : 1 ≤ α)
    (hlo : 2 ^ ℓ ≤ o_pred) :
    (memVolume s (2 ^ (ℓ + 1) - 1) : ℝ) ≤ 4 * α ^ 2 * (memVolume s o_true : ℝ) := by
  have hup : ((2 ^ (ℓ + 1) - 1 : ℕ) : ℝ) ≤ (2 * α) * (o_true : ℝ) := by
    have h1 : ((2 ^ (ℓ + 1) - 1 : ℕ) : ℝ) ≤ 2 * (o_pred : ℝ) := by
      exact_mod_cast le_trans (dyadic_upper_le_two_mul_lower ℓ) (by omega)
    nlinarith
  have hvol := memVolume_le_sq_mul_memVolume (s := s) ho hup (by linarith : 1 ≤ 2 * α)
  linarith [show (2 * α) ^ 2 = 4 * α ^ 2 by ring]

private lemma card_predBucket_eq_sum_predCount [Fintype ι] (predOut : ι → ℕ) (ℓ : ℕ) :
    (predBucket predOut ℓ).card =
      ∑ o ∈ Finset.Icc (2 ^ ℓ) (2 ^ (ℓ + 1) - 1), predCount predOut o := by
  have hpart : (predBucket predOut ℓ).card =
      ∑ o ∈ Finset.Icc (2 ^ ℓ) (2 ^ (ℓ + 1) - 1),
        ((predBucket predOut ℓ).filter (fun i ↦ predOut i = o)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun i hi ↦ Finset.mem_Icc.mpr ((mem_predBucket predOut ℓ i).mp hi))
  rw [hpart]
  refine Finset.sum_congr rfl (fun o ho ↦ ?_)
  rw [Finset.mem_Icc] at ho; congr 1; ext i
  simp only [Finset.mem_filter, mem_predBucket, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ ho.1, h ▸ ho.2⟩, h⟩⟩

private lemma memVolume_le_bucketVolumeOver_of_subset [Fintype ι] {s ℓ : ℕ}
    {req : ι → KVRequest} {predOut : ι → ℕ} (sched : KVSchedule ι)
    (hprompt : ∀ i : ι, (req i).promptSize = s)
    (S : Finset ι) (hS : S ⊆ predBucket predOut ℓ) (I : Finset ℕ)
    (hsub : ∀ i ∈ S, Finset.Icc (sched.start i + 1) (sched.start i + (req i).outputLen) ⊆ I) :
    (∑ i ∈ S, memVolume s (req i).outputLen) ≤ bucketVolumeOver req predOut sched ℓ I := by
  rw [bucketVolumeOver, Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum (fun i hi ↦ ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ ↦ Nat.zero_le _))
  have hstep : (∑ t ∈ Finset.Icc (sched.start i + 1) (sched.start i + (req i).outputLen),
      if sched.isActiveAt req i t then (req i).promptSize + (t - sched.start i) else 0) ≤
      ∑ t ∈ I,
        if sched.isActiveAt req i t then (req i).promptSize + (t - sched.start i) else 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (hsub i hi) (fun _ _ _ ↦ Nat.zero_le _)
  refine le_trans ?_ hstep
  rw [memVolume_eq_sum]
  refine le_of_eq (Finset.sum_nbij' (fun j ↦ sched.start i + j) (fun t ↦ t - sched.start i)
    (fun j hj ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ by simp) (fun t ht ↦ ?_) (fun j hj ↦ ?_))
  · rw [Finset.mem_Icc] at hj ⊢; omega
  · rw [Finset.mem_Icc] at ht ⊢; omega
  · rw [Finset.mem_Icc] at ht; omega
  · rw [Finset.mem_Icc] at hj
    have hact : sched.isActiveAt req i (sched.start i + j) := by
      rw [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply]; omega
    simp only [hact, ↓reduceIte, hprompt i]; omega

private lemma bucketVolumeOver_le_card_mul_memVolume [Fintype ι] {s ℓ : ℕ}
    {req : ι → KVRequest} {predOut : ι → ℕ} (sched : KVSchedule ι) (I : Finset ℕ)
    (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpred : ∀ i : ι, (req i).outputLen ≤ predOut i) :
    bucketVolumeOver req predOut sched ℓ I ≤
      (predBucket predOut ℓ).card * memVolume s (2 ^ (ℓ + 1) - 1) := by
  rw [bucketVolumeOver, Finset.sum_comm]
  have hterm : ∀ i ∈ predBucket predOut ℓ,
      (∑ t ∈ I, if sched.isActiveAt req i t then (req i).promptSize + (t - sched.start i) else 0) ≤
        memVolume s (2 ^ (ℓ + 1) - 1) := by
    intro i hi
    let T : ℕ := I.sup id
    have hsub : I ⊆ insert 0 (Finset.Icc 1 T) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ht0, Finset.le_sup (f := id) ht⟩)
    have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun t ↦
        if sched.isActiveAt req i t then (req i).promptSize + (t - sched.start i) else 0)
      (fun _ _ _ ↦ Nat.zero_le _)
    have h0not : (0 : ℕ) ∉ Finset.Icc 1 T := by simp
    rw [Finset.sum_insert h0not] at hle1
    simp only [KVSchedule.isActiveAt_iff, Nat.not_lt_zero, false_and, ↓reduceIte, zero_add] at hle1
    refine le_trans hle1 (le_trans (sched.sum_active_mem_le_memVolume req i T) ?_)
    rw [hprompt i]
    exact memVolume_mono (le_trans (hpred i) ((mem_predBucket predOut ℓ i).mp hi).2)
  exact le_trans (Finset.sum_le_sum hterm) (by simp [smul_eq_mul])

private lemma bucketVolumeOver_sum_disjoint_le [Fintype ι] {s ℓ K : ℕ}
    {req : ι → KVRequest} {predOut : ι → ℕ} (sched : KVSchedule ι)
    (F : Fin K → Finset ℕ) (hdisj : Pairwise (Function.onFun Disjoint F))
    (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpred : ∀ i : ι, (req i).outputLen ≤ predOut i) :
    ∑ r : Fin K, bucketVolumeOver req predOut sched ℓ (F r) ≤
      (predBucket predOut ℓ).card * memVolume s (2 ^ (ℓ + 1) - 1) := by
  have hunion : (∑ r : Fin K, bucketVolumeOver req predOut sched ℓ (F r)) =
      bucketVolumeOver req predOut sched ℓ (Finset.univ.biUnion F) := by
    simp only [bucketVolumeOver]
    rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne ↦ hdisj hne)]
  rw [hunion]
  exact bucketVolumeOver_le_card_mul_memVolume sched _ hprompt hpred

end BucketDefs

/-! ### Peak-to-Volume Inequality (`claim:vol-around2` and `claim:vol-around`) -/

section PeakToVolume
variable {ι : Type*}

/-- **Claim `claim:vol-around2` (`robustUBApp.tex:20-26`)**: over any three consecutive intervals
`I₁, I₂, I₃` of length `o_bar = 2 ^ (ℓ + 1) - 1`, if only requests from `predBucket predOut ℓ`
are active during `I₂`, then `vol_ℓ(I₁ ∪ I₂ ∪ I₃) ≥ (1 / (4 * α ^ 2)) * peak(I₂) *
vol_{o_bar} / (s + o_bar)`. -/
theorem claim_vol_around_robust [Fintype ι] {s ℓ a : ℕ} {α : ℝ}
    {req : ι → KVRequest} {predOut : ι → ℕ} (sched : KVSchedule ι)
    (ha : 1 ≤ a) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hpred : ∀ i : ι,
      (req i).outputLen ≤ predOut i ∧ (predOut i : ℝ) ≤ α * ((req i).outputLen : ℝ))
    (hα : 1 ≤ α)
    (honly : ∀ t ∈ Finset.Icc (a + (2 ^ (ℓ + 1) - 1)) (a + 2 * (2 ^ (ℓ + 1) - 1) - 1),
      ∀ j : ι, sched.isActiveAt req j t → j ∈ predBucket predOut ℓ) :
    let o_bar := 2 ^ (ℓ + 1) - 1
    let I₁ := Finset.Icc a (a + o_bar - 1)
    let I₂ := Finset.Icc (a + o_bar) (a + 2 * o_bar - 1)
    let I₃ := Finset.Icc (a + 2 * o_bar) (a + 3 * o_bar - 1)
    (1 / (4 * α ^ 2)) * (peakMemOver req sched I₂ : ℝ) *
        ((memVolume s o_bar : ℝ) / ((s : ℝ) + (o_bar : ℝ))) ≤
      (bucketVolumeOver req predOut sched ℓ (I₁ ∪ I₂ ∪ I₃) : ℝ) := by
  dsimp only
  set o_bar := 2 ^ (ℓ + 1) - 1
  set I₁ := Finset.Icc a (a + o_bar - 1)
  set I₂ := Finset.Icc (a + o_bar) (a + 2 * o_bar - 1)
  set I₃ := Finset.Icc (a + 2 * o_bar) (a + 3 * o_bar - 1)
  have hob_pos : 1 ≤ o_bar := dyadic_upper_pos ℓ
  have hI₂_ne : I₂.Nonempty := ⟨a + o_bar, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨t_tilde, ht_mem, ht_peak⟩ :=
    Finset.exists_mem_eq_sup' hI₂_ne (fun t ↦ sched.memUsageAt req t)
  have hpeak_eq : peakMemOver req sched I₂ = sched.memUsageAt req t_tilde := by
    rw [peakMemOver_def]; rw [Finset.sup'_eq_sup] at ht_peak; exact ht_peak
  let A : Finset ι := (predBucket predOut ℓ).filter (fun i ↦ sched.isActiveAt req i t_tilde)
  have hmem_le_card : sched.memUsageAt req t_tilde ≤ A.card * (s + o_bar) := by
    rw [KVSchedule.memUsageAt_eq_sum_ite, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i ↦ sched.isActiveAt req i t_tilde) = A := by
      ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨honly t_tilde ht_mem i h, h⟩, fun h ↦ h.2⟩
    rw [hfilt]
    refine le_trans (Finset.sum_le_sum (fun i hi ↦ ?_))
      (by rw [Finset.sum_const, smul_eq_mul])
    obtain ⟨hbu, hact⟩ := Finset.mem_filter.mp hi
    rw [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply] at hact
    have ho_le := (hpred i).1
    have hpo_le := ((mem_predBucket predOut ℓ i).mp hbu).2
    rw [hprompt i]; omega
  have hvol_ge_sum : (∑ i ∈ A, memVolume s (req i).outputLen) ≤
      bucketVolumeOver req predOut sched ℓ (I₁ ∪ I₂ ∪ I₃) := by
    refine memVolume_le_bucketVolumeOver_of_subset sched hprompt A (Finset.filter_subset _ _) _ ?_
    intro i hi t ht
    obtain ⟨hbu, hact⟩ := Finset.mem_filter.mp hi
    rw [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply] at hact
    rw [Finset.mem_Icc] at ht
    have ht_icc := Finset.mem_Icc.mp ht_mem
    have ho_le : (req i).outputLen ≤ o_bar :=
      le_trans (hpred i).1 ((mem_predBucket predOut ℓ i).mp hbu).2
    simp only [I₁, I₂, I₃, Finset.mem_union, Finset.mem_Icc]; omega
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hden1 : 0 < 4 * α ^ 2 := by positivity
  have hden2 : 0 < (s : ℝ) + (o_bar : ℝ) := by positivity
  have hvol_ob : (A.card : ℝ) * (memVolume s o_bar : ℝ) ≤
      4 * α ^ 2 * (bucketVolumeOver req predOut sched ℓ (I₁ ∪ I₂ ∪ I₃) : ℝ) := by
    calc (A.card : ℝ) * (memVolume s o_bar : ℝ)
        = ∑ _i ∈ A, (memVolume s o_bar : ℝ) := by simp
      _ ≤ ∑ i ∈ A, 4 * α ^ 2 * (memVolume s (req i).outputLen : ℝ) := Finset.sum_le_sum (fun i hi ↦
          memVolume_dyadic_upper_le_four_sq_mul (hpos i) (hpred i).2 hα
            ((mem_predBucket predOut ℓ i).mp (Finset.mem_filter.mp hi).1).1)
      _ = 4 * α ^ 2 * ∑ i ∈ A, (memVolume s (req i).outputLen : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ 4 * α ^ 2 * (bucketVolumeOver req predOut sched ℓ (I₁ ∪ I₂ ∪ I₃) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hvol_ge_sum) (le_of_lt hden1)
  have hpeakR : (peakMemOver req sched I₂ : ℝ) ≤ (A.card : ℝ) * ((s : ℝ) + (o_bar : ℝ)) := by
    rw [hpeak_eq]; exact_mod_cast hmem_le_card
  have hmul := mul_le_mul_of_nonneg_right hpeakR (Nat.cast_nonneg (memVolume s o_bar))
  rw [one_div, mul_assoc, inv_mul_le_iff₀ hden1, div_eq_mul_inv, ← mul_assoc,
    mul_inv_le_iff₀ hden2]
  nlinarith

/-- **Claim `claim:vol-around` (`Stochastic2.tex:129-135`)**: exact-prediction (`α = 1`)
peak-to-volume inequality over three consecutive intervals of length `o_bar = 2 ^ (ℓ + 1) - 1`. -/
theorem claim_vol_around_exact [Fintype ι] {s ℓ a : ℕ}
    {req : ι → KVRequest} (sched : KVSchedule ι)
    (ha : 1 ≤ a) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (honly : ∀ t ∈ Finset.Icc (a + (2 ^ (ℓ + 1) - 1)) (a + 2 * (2 ^ (ℓ + 1) - 1) - 1),
      ∀ j : ι, sched.isActiveAt req j t → j ∈ predBucket (fun i ↦ (req i).outputLen) ℓ) :
    let o_bar := 2 ^ (ℓ + 1) - 1
    let I₁ := Finset.Icc a (a + o_bar - 1)
    let I₂ := Finset.Icc (a + o_bar) (a + 2 * o_bar - 1)
    let I₃ := Finset.Icc (a + 2 * o_bar) (a + 3 * o_bar - 1)
    (1 / 4 : ℝ) * (peakMemOver req sched I₂ : ℝ) *
        ((memVolume s o_bar : ℝ) / ((s : ℝ) + (o_bar : ℝ))) ≤
      (bucketVolumeOver req (fun i ↦ (req i).outputLen) sched ℓ (I₁ ∪ I₂ ∪ I₃) : ℝ) := by
  have h := claim_vol_around_robust (predOut := fun i ↦ (req i).outputLen) (α := 1)
    sched ha hprompt hpos (fun _ ↦ ⟨le_rfl, by simp⟩) le_rfl honly
  norm_num at h ⊢; exact h

end PeakToVolume

/-! ### Per-Bucket Active Span Bound (`lemma:UBo2` and `lemma:UBo`) -/

section BucketSpanBound
variable {ι : Type*}

private lemma mem_sortedWaitingBy_aux [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    (req : ι → KVRequest) (started : ι → Option ℕ) (t : ℕ) (i : ι) :
    i ∈ sortedWaitingBy key req started t ↔ i ∈ waitingSet req started t := by
  change i ∈ (waitingSet req started t).sort (lexNatLe key) ↔ _
  exact Finset.mem_sort _

private lemma greedyStateBefore_zero_eq [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    (M : ℕ) (req : ι → KVRequest) (predOut : ι → ℕ) :
    greedyStateBefore key M req predOut 0 = fun _ ↦ none := rfl

private lemma greedyStateBefore_succ_eq [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    (M : ℕ) (req : ι → KVRequest) (predOut : ι → ℕ) (m : ℕ) :
    greedyStateBefore key M req predOut (m + 1) =
      advanceStarted (greedyStateBefore key M req predOut m) m
        (greedySelectBatchBy key M req predOut (greedyStateBefore key M req predOut m) m) := by
  cases m <;> rfl

private lemma advanceStarted_apply_aux [DecidableEq ι] (started : ι → Option ℕ) (t : ℕ)
    (U : Finset ι) (i : ι) :
    advanceStarted started t U i =
      match started i with
      | some p => some p
      | none => if i ∈ U then some t else none := rfl

private lemma mcsf_stateBefore_empty_feasible [Fintype ι] [LinearOrder ι] (M : ℕ)
    (req : ι → KVRequest) (predOut : ι → ℕ) (t : ℕ) :
    IsBatchFeasible M req predOut (greedyStateBefore predOut M req predOut t) t ∅ := by
  have hboth :
      (∀ i p, greedyStateBefore predOut M req predOut t i = some p → p < t) ∧
        IsBatchFeasible M req predOut (greedyStateBefore predOut M req predOut t) t ∅ := by
    induction t with
    | zero =>
      refine ⟨fun _ _ hp ↦ by simp [greedyStateBefore_zero_eq] at hp, fun t' _ ↦ ?_⟩
      simp [predMemStep_def, greedyStateBefore_zero_eq]
    | succ m ih =>
      obtain ⟨ih_lt, ih_feas⟩ := ih
      refine ⟨fun i p hp ↦ ?_, ?_⟩
      · rw [greedyStateBefore_succ_eq, advanceStarted_apply_aux] at hp
        cases hst : greedyStateBefore predOut M req predOut m i with
        | some q =>
          have hq := ih_lt i q hst
          rw [hst] at hp
          cases hp
          exact Nat.lt_succ_of_le (le_of_lt hq)
        | none =>
          rw [hst] at hp
          dsimp only at hp
          split_ifs at hp
          cases hp
          exact Nat.lt_succ_self m
      · have hsel_feas := mcsfSelectBatch_feasible (M := M) ih_feas
        change IsBatchFeasible M req predOut (greedyStateBefore predOut M req predOut m) m
          (greedySelectBatchBy predOut M req predOut
            (greedyStateBefore predOut M req predOut m) m) at hsel_feas
        intro t' ht'
        refine le_trans ?_ (hsel_feas t' (by omega))
        rw [predMemStep_def, predMemStep_def]
        refine Finset.sum_le_sum (fun i _ ↦ ?_)
        rw [greedyStateBefore_succ_eq, advanceStarted_apply_aux]
        cases hst : greedyStateBefore predOut M req predOut m i with
        | some p =>
          have hp := ih_lt i p hst
          dsimp only
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 ⟨hp, by omega, h1.2.2.1, h1.2.2.2⟩
          · exact Nat.zero_le _
          · exact le_rfl
        | none =>
          dsimp only
          by_cases hiU : i ∈ greedySelectBatchBy predOut M req predOut
              (greedyStateBefore predOut M req predOut m) m
          · simp only [hiU, ↓reduceIte, true_and]
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; exact h2 ⟨h1.2.2.1, h1.2.2.2⟩
            · exact Nat.zero_le _
            · exact le_rfl
          · simp [hiU]
  exact hboth.2

private lemma mcsfLe_trans {predOut : ι → ℕ} [LinearOrder ι] {a b c : ι}
    (hab : mcsfLe predOut a b) (hbc : mcsfLe predOut b c) : mcsfLe predOut a c := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1.symm ▸ h3)
  · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩

private lemma mcsfLe_antisymm {predOut : ι → ℕ} [LinearOrder ι] {a b : ι}
    (hab : mcsfLe predOut a b) (hba : mcsfLe predOut b a) : a = b := by
  rcases hab with h1 | ⟨_, h2⟩ <;> rcases hba with h3 | ⟨_, h4⟩ <;>
    [omega; omega; omega; exact le_antisymm h2 h4]

private lemma mcsf_mem_selectBatch_of_mcsfLe [Fintype ι] [LinearOrder ι] {M : ℕ}
    {req : ι → KVRequest} {predOut : ι → ℕ} {started : ι → Option ℕ} {t : ℕ} {x i : ι}
    (hongoing : IsBatchFeasible M req predOut started t ∅)
    (hxwait : x ∈ waitingSet req started t)
    (hisel : i ∈ mcsfSelectBatch M req predOut started t)
    (hxle : mcsfLe predOut x i) :
    x ∈ mcsfSelectBatch M req predOut started t := by
  by_contra hxnot
  obtain ⟨y, hywait, hyle, hyfail⟩ := mcsfSelectBatch_not_mem_imp (M := M) hxwait hxnot
  have hyi : mcsfLe predOut y i := mcsfLe_trans hyle hxle
  set L := sortedWaitingBy predOut req started t
  obtain ⟨k, hklen, heq, _⟩ := mcsfSelectBatch_eq_longest_feasible_prefix (M := M) hongoing
  have hi_take : i ∈ (L.take k).toFinset := by rwa [← heq]
  obtain ⟨idx_i, hidx_i, hget_i⟩ := List.getElem_of_mem (List.mem_toFinset.mp hi_take)
  rw [List.length_take, Nat.min_eq_left hklen] at hidx_i
  rw [List.getElem_take] at hget_i
  obtain ⟨idx_y, hidx_y, hget_y⟩ :=
    List.getElem_of_mem ((mem_sortedWaitingBy_aux _ _ _ _ y).mpr hywait)
  have hidx_le : idx_y ≤ idx_i := by
    by_contra hgt
    have hpair : mcsfLe predOut L[idx_i] L[idx_y] :=
      List.pairwise_iff_getElem.mp (Finset.pairwise_sort _ _) idx_i idx_y
        (lt_of_lt_of_le hidx_i hklen) hidx_y (by omega)
    rw [hget_i, hget_y] at hpair
    have hy_eq_i : y = i := mcsfLe_antisymm hyi hpair
    subst hy_eq_i
    rw [Finset.insert_eq_of_mem hisel] at hyfail
    exact hyfail (mcsfSelectBatch_feasible hongoing)
  have hy_take : y ∈ (L.take k).toFinset := by
    rw [List.mem_toFinset]
    have hlt_k : idx_y < (L.take k).length := by rw [List.length_take, Nat.min_eq_left hklen]; omega
    rw [← hget_y, ← (List.getElem_take : (L.take k)[idx_y] = L[idx_y])]
    exact List.getElem_mem hlt_k
  rw [← heq] at hy_take
  rw [Finset.insert_eq_of_mem hy_take] at hyfail
  exact hyfail (mcsfSelectBatch_feasible hongoing)

private lemma mcsf_start_le_of_predOut_lt [Fintype ι] [LinearOrder ι] {M : ℕ}
    {req : ι → KVRequest} {predOut : ι → ℕ}
    (hvalid : ∀ i : ι,
      1 ≤ (req i).outputLen ∧ (req i).outputLen ≤ predOut i ∧ (req i).promptSize + predOut i ≤ M)
    (harr : ∀ i : ι, (req i).arrival = 0)
    {j i : ι} (hlt : predOut j < predOut i) :
    (mcsfSchedule M req predOut).start j ≤ (mcsfSchedule M req predOut).start i := by
  by_contra hgt
  set sched := mcsfSchedule M req predOut
  set st := greedyStateBefore predOut M req predOut
  set t := sched.start i
  have hspec_i := mcsfSchedule_started_spec hvalid i
  have hspec_j := mcsfSchedule_started_spec hvalid j
  have hlt_j : t < (mcsfSchedule M req predOut).start j := by
    change sched.start i < sched.start j; omega
  obtain ⟨x, hxwait, hxle, hxfail⟩ := hspec_j.2.2 t hlt_j (by rw [harr j]; exact Nat.zero_le t)
  have hxi : mcsfLe predOut x i := by
    rcases hxle with h1 | ⟨h1, _⟩ <;> [exact Or.inl (lt_trans h1 hlt); exact Or.inl (h1 ▸ hlt)]
  have hongoing := mcsf_stateBefore_empty_feasible M req predOut t
  have hxsel := mcsf_mem_selectBatch_of_mcsfLe hongoing hxwait hspec_i.2.1 hxi
  rw [Finset.insert_eq_of_mem hxsel] at hxfail
  exact hxfail (mcsfSelectBatch_feasible hongoing)

private lemma mcsf_smaller_bucket_start_le [Fintype ι] [LinearOrder ι] {M : ℕ}
    {req : ι → KVRequest} {predOut : ι → ℕ}
    (hvalid : ∀ i : ι,
      1 ≤ (req i).outputLen ∧ (req i).outputLen ≤ predOut i ∧ (req i).promptSize + predOut i ≤ M)
    (harr : ∀ i : ι, (req i).arrival = 0)
    {ℓ : ℕ} (hne : (predBucket predOut ℓ).Nonempty) {j : ι} (hj : predOut j < 2 ^ ℓ) :
    (mcsfSchedule M req predOut).start j ≤
      bucketFirstStart predOut (mcsfSchedule M req predOut) ℓ hne := by
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := exists_mem_predBucket_start_eq_first (sched :=
    mcsfSchedule M req predOut) hne
  rw [← hi₀_eq]
  exact mcsf_start_le_of_predOut_lt hvalid harr
    (lt_of_lt_of_le hj ((mem_predBucket predOut ℓ i₀).mp hi₀).1)

private lemma mcsf_larger_bucket_le_start [Fintype ι] [LinearOrder ι] {M : ℕ}
    {req : ι → KVRequest} {predOut : ι → ℕ}
    (hvalid : ∀ i : ι,
      1 ≤ (req i).outputLen ∧ (req i).outputLen ≤ predOut i ∧ (req i).promptSize + predOut i ≤ M)
    (harr : ∀ i : ι, (req i).arrival = 0)
    {ℓ : ℕ} (hne : (predBucket predOut ℓ).Nonempty) {j : ι} (hj : 2 ^ (ℓ + 1) - 1 < predOut j) :
    bucketLastStart predOut (mcsfSchedule M req predOut) ℓ hne ≤
      (mcsfSchedule M req predOut).start j := by
  obtain ⟨i₁, hi₁, hi₁_eq⟩ := exists_mem_predBucket_start_eq_last (sched :=
    mcsfSchedule M req predOut) hne
  rw [← hi₁_eq]
  exact mcsf_start_le_of_predOut_lt hvalid harr
    (lt_of_le_of_lt ((mem_predBucket predOut ℓ i₁).mp hi₁).2 hj)

private lemma mcsf_block_volume_lower_bound [Fintype ι] [LinearOrder ι] {M s ℓ m : ℕ} {α : ℝ}
    {req : ι → KVRequest} {predOut : ι → ℕ}
    (harr : ∀ i : ι, (req i).arrival = 0) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hpred : ∀ i : ι,
      (req i).outputLen ≤ predOut i ∧ (predOut i : ℝ) ≤ α * ((req i).outputLen : ℝ))
    (hα : 1 ≤ α) (hM : ∀ i : ι, 2 * (s + predOut i) ≤ M)
    (hne : (predBucket predOut ℓ).Nonempty) (hm1 : 1 ≤ m)
    (hmlt : bucketFirstStart predOut (mcsfSchedule M req predOut) ℓ hne +
      m * (2 ^ (ℓ + 1) - 1) < bucketLastStart predOut (mcsfSchedule M req predOut) ℓ hne) :
    let sched := mcsfSchedule M req predOut
    let o_bar := 2 ^ (ℓ + 1) - 1
    let tFirst := bucketFirstStart predOut sched ℓ hne
    let B := Finset.Icc (tFirst + (m - 1) * o_bar) (tFirst + (m + 2) * o_bar - 1)
    ((M : ℝ) * (o_bar : ℝ)) / (16 * α ^ 2) < (bucketVolumeOver req predOut sched ℓ B : ℝ) := by
  dsimp only
  set sched := mcsfSchedule M req predOut
  set o_bar := 2 ^ (ℓ + 1) - 1
  set tFirst := bucketFirstStart predOut sched ℓ hne
  have hob_pos : 1 ≤ o_bar := dyadic_upper_pos ℓ
  have hvalid : ∀ i : ι,
      1 ≤ (req i).outputLen ∧ (req i).outputLen ≤ predOut i ∧ (req i).promptSize + predOut i ≤ M :=
    fun i ↦ ⟨hpos i, (hpred i).1, by have := hM i; rw [hprompt i]; omega⟩
  obtain ⟨i₁, hi₁, hi₁_eq⟩ := exists_mem_predBucket_start_eq_last (sched := sched) hne
  set t := tFirst + m * o_bar
  obtain ⟨t', ht'_icc, hhigh⟩ := mcsfSchedule_exists_high_predMem_of_lt_start
    hvalid hprompt (by rw [hi₁_eq]; exact hmlt : t < sched.start i₁)
    (by rw [harr i₁]; exact Nat.zero_le t)
  dsimp only at hhigh; rw [Finset.mem_Icc] at ht'_icc
  let S : Finset ι := Finset.univ.filter
    (fun j ↦ sched.start j ≤ t ∧ t < sched.start j + (req j).outputLen ∧
      sched.start j < t' ∧ t' ≤ sched.start j + predOut j)
  have hS_sub : S ⊆ predBucket predOut ℓ := by
    intro j hj
    obtain ⟨hst_le, _, _, ht'_le⟩ := (Finset.mem_filter.mp hj).2
    rw [mem_predBucket]
    refine ⟨?_, ?_⟩
    · by_contra hlt_lo
      have hst_j : sched.start j ≤ tFirst :=
        mcsf_smaller_bucket_start_le hvalid harr hne (Nat.lt_of_not_ge hlt_lo)
      have h1 : 1 * o_bar ≤ m * o_bar := Nat.mul_le_mul_right o_bar hm1
      have hpow : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := pow_succ' 2 ℓ
      have h2 : 2 ^ ℓ ≤ o_bar := by dsimp [o_bar]; omega
      omega
    · by_contra hgt_up
      have hst_j : bucketLastStart predOut sched ℓ hne ≤ sched.start j :=
        mcsf_larger_bucket_le_start hvalid harr hne (Nat.lt_of_not_ge hgt_up)
      omega
  have hM_lt_sum : M < 2 * ∑ j ∈ S, (s + (t' - sched.start j)) := by
    have hsum_eq : (∑ j ∈ S, (s + (t' - sched.start j))) =
        ∑ j : ι with sched.start j ≤ t ∧ t < sched.start j + (req j).outputLen ∧
            sched.start j < t' ∧ t' ≤ sched.start j + predOut j,
          (s + (t' - sched.start j)) := rfl
    have hhigh' : M < (∑ j ∈ S, (s + (t' - sched.start j))) + (s + predOut i₁) := by
      simpa [hsum_eq] using hhigh
    have hi₁M := hM i₁
    omega
  have hvol_le : (∑ j ∈ S, memVolume s (req j).outputLen) ≤
      bucketVolumeOver req predOut sched ℓ
        (Finset.Icc (tFirst + (m - 1) * o_bar) (tFirst + (m + 2) * o_bar - 1)) := by
    refine memVolume_le_bucketVolumeOver_of_subset sched hprompt S hS_sub _ ?_
    intro j hj u hu
    obtain ⟨_, _, hlt_t', ht'_le⟩ := (Finset.mem_filter.mp hj).2
    have hj_bu := (mem_predBucket predOut ℓ j).mp (hS_sub hj)
    rw [Finset.mem_Icc] at hu ⊢
    have ho_le : (req j).outputLen ≤ o_bar := le_trans (hpred j).1 hj_bu.2
    have h1 : (m - 1) * o_bar + o_bar = m * o_bar := by
      cases m with | zero => omega | succ m' => simp [Nat.succ_mul]
    have h2 : (m + 2) * o_bar = m * o_bar + o_bar + o_bar := by ring
    omega
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hterm_R : ∀ j ∈ S,
      (o_bar : ℝ) * ((s : ℝ) + ((t' - sched.start j : ℕ) : ℝ)) ≤
        8 * α ^ 2 * (memVolume s (req j).outputLen : ℝ) := by
    intro j hj
    obtain ⟨_, _, _, ht'_le⟩ := (Finset.mem_filter.mp hj).2
    have hj_bu := (mem_predBucket predOut ℓ j).mp (hS_sub hj)
    have hstep_le : (s : ℝ) + ((t' - sched.start j : ℕ) : ℝ) ≤ (s : ℝ) + (o_bar : ℝ) := by
      exact_mod_cast (by omega : s + (t' - sched.start j) ≤ s + o_bar)
    have hmul_vol : (o_bar : ℝ) * ((s : ℝ) + (o_bar : ℝ)) ≤ 2 * (memVolume s o_bar : ℝ) := by
      exact_mod_cast le_of_lt (mul_add_lt_two_mul_memVolume s hob_pos)
    have hvol_j := memVolume_dyadic_upper_le_four_sq_mul (s := s) (ℓ := ℓ)
      (hpos j) (hpred j).2 hα hj_bu.1
    have hob_nonneg : (0 : ℝ) ≤ (o_bar : ℝ) := Nat.cast_nonneg o_bar
    calc (o_bar : ℝ) * ((s : ℝ) + ((t' - sched.start j : ℕ) : ℝ))
        ≤ (o_bar : ℝ) * ((s : ℝ) + (o_bar : ℝ)) := mul_le_mul_of_nonneg_left hstep_le hob_nonneg
      _ ≤ 2 * (memVolume s o_bar : ℝ) := hmul_vol
      _ ≤ 2 * (4 * α ^ 2 * (memVolume s (req j).outputLen : ℝ)) := by linarith
      _ = 8 * α ^ 2 * (memVolume s (req j).outputLen : ℝ) := by ring
  have hM_R : (M : ℝ) < 2 * ∑ j ∈ S, ((s : ℝ) + ((t' - sched.start j : ℕ) : ℝ)) := by
    exact_mod_cast hM_lt_sum
  have hob_Rpos : (0 : ℝ) < (o_bar : ℝ) := Nat.cast_pos.mpr hob_pos
  have hsum_R : (o_bar : ℝ) * ∑ j ∈ S, ((s : ℝ) + ((t' - sched.start j : ℕ) : ℝ)) ≤
      8 * α ^ 2 * (bucketVolumeOver req predOut sched ℓ
        (Finset.Icc (tFirst + (m - 1) * o_bar) (tFirst + (m + 2) * o_bar - 1)) : ℝ) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum hterm_R) ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hvol_le) (by positivity)
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 16 * α ^ 2)]
  nlinarith

private lemma mcsf_bucket_start_span_bound_robust [Fintype ι] [LinearOrder ι] {M s ℓ : ℕ} {α : ℝ}
    {req : ι → KVRequest} {predOut : ι → ℕ}
    (harr : ∀ i : ι, (req i).arrival = 0) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hpred : ∀ i : ι,
      (req i).outputLen ≤ predOut i ∧ (predOut i : ℝ) ≤ α * ((req i).outputLen : ℝ))
    (hα : 1 ≤ α) (hM : ∀ i : ι, 2 * (s + predOut i) ≤ M)
    (hne : (predBucket predOut ℓ).Nonempty) :
    let sched := mcsfSchedule M req predOut
    let o_bar := 2 ^ (ℓ + 1) - 1
    ((bucketLastStart predOut sched ℓ hne - bucketFirstStart predOut sched ℓ hne : ℕ) : ℝ) ≤
      (192 * α ^ 2 / (M : ℝ)) *
        ∑ o ∈ Finset.Icc (2 ^ ℓ) o_bar, (predCount predOut o : ℝ) * (memVolume s o : ℝ) +
        4 * (o_bar : ℝ) := by
  dsimp only
  set sched := mcsfSchedule M req predOut
  set o_bar := 2 ^ (ℓ + 1) - 1
  set tFirst := bucketFirstStart predOut sched ℓ hne
  set tLast := bucketLastStart predOut sched ℓ hne
  by_contra hgt; push Not at hgt
  have hob_pos : 1 ≤ o_bar := dyadic_upper_pos ℓ
  have ⟨i₀, _⟩ := hne
  have hM_pos : 1 ≤ M := by have := hM i₀; have := hpos i₀; have := (hpred i₀).1; omega
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hobR_pos : (0 : ℝ) < (o_bar : ℝ) := Nat.cast_pos.mpr hob_pos
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  let V : ℝ := ∑ o ∈ Finset.Icc (2 ^ ℓ) o_bar, (predCount predOut o : ℝ) * (memVolume s o : ℝ)
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg (fun _ _ ↦ by positivity)
  let q : ℝ := (64 * α ^ 2 * V) / ((M : ℝ) * (o_bar : ℝ))
  have hq_nonneg : 0 ≤ q := by positivity
  let K : ℕ := Nat.floor q + 1
  have hK_pos : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hq_lt_K : q < (K : ℝ) := by
    dsimp only [K]; push_cast; exact Nat.lt_floor_add_one q
  have hK_le_q1 : (K : ℝ) ≤ q + 1 := by
    dsimp only [K]; push_cast; linarith [Nat.floor_le hq_nonneg]
  have hblock_fit : tFirst + (3 * K - 1) * o_bar < tLast := by
    have h1 : (((3 * K - 1) * o_bar : ℕ) : ℝ) ≤
        (192 * α ^ 2 / (M : ℝ)) * V + 2 * (o_bar : ℝ) := by
      have hK3 : (3 * (K : ℝ) - 1) * (o_bar : ℝ) ≤ 3 * (q + 1) * (o_bar : ℝ) - (o_bar : ℝ) := by
        nlinarith
      have hq_mul : 3 * (q + 1) * (o_bar : ℝ) - (o_bar : ℝ) =
          (192 * α ^ 2 / (M : ℝ)) * V + 2 * (o_bar : ℝ) := by dsimp only [q]; field_simp; ring
      have hcast_sub : (((3 * K - 1) * o_bar : ℕ) : ℝ) = (3 * (K : ℝ) - 1) * (o_bar : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 3 * K)]; push_cast; ring
      linarith
    have hnatR : (((3 * K - 1) * o_bar : ℕ) : ℝ) < ((tLast - tFirst : ℕ) : ℝ) := by linarith
    have hnat : (3 * K - 1) * o_bar < tLast - tFirst := Nat.cast_lt.mp hnatR
    omega
  let F : Fin K → Finset ℕ := fun r ↦
    Finset.Icc (tFirst + (3 * r.1 + 1) * o_bar) (tFirst + (3 * r.1 + 4) * o_bar - 1)
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    intro r₁ r₂ hne_r
    change Disjoint (F r₁) (F r₂)
    rw [Finset.disjoint_left]; intro u hu₁ hu₂; rw [Finset.mem_Icc] at hu₁ hu₂
    have hne_val : r₁.1 ≠ r₂.1 := fun h ↦ hne_r (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt_r
    · have := Nat.mul_le_mul_right o_bar (by omega : 3 * r₁.1 + 4 ≤ 3 * r₂.1 + 1)
      have hpos1 : 1 ≤ (3 * r₁.1 + 4) * o_bar := Nat.mul_pos (by omega) hob_pos
      omega
    · have := Nat.mul_le_mul_right o_bar (by omega : 3 * r₂.1 + 4 ≤ 3 * r₁.1 + 1)
      have hpos2 : 1 ≤ (3 * r₂.1 + 4) * o_bar := Nat.mul_pos (by omega) hob_pos
      omega
  have hlower_each : ∀ r : Fin K,
      ((M : ℝ) * (o_bar : ℝ)) / (16 * α ^ 2) <
        (bucketVolumeOver req predOut sched ℓ (F r) : ℝ) := by
    intro r
    have hmlt : tFirst + (3 * r.1 + 2) * o_bar < tLast := by
      have := Nat.mul_le_mul_right o_bar (by have := r.2; omega : 3 * r.1 + 2 ≤ 3 * K - 1); omega
    have hb_eq : F r =
        Finset.Icc (tFirst + (3 * r.1 + 2 - 1) * o_bar)
          (tFirst + (3 * r.1 + 2 + 2) * o_bar - 1) := rfl
    rw [hb_eq]
    exact mcsf_block_volume_lower_bound harr hprompt hpos hpred hα hM hne (by omega) hmlt
  have hlower_sum : (K : ℝ) * (((M : ℝ) * (o_bar : ℝ)) / (16 * α ^ 2)) <
      ∑ r : Fin K, (bucketVolumeOver req predOut sched ℓ (F r) : ℝ) := by
    have hlt_sum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩
      (fun r _ ↦ hlower_each r)
    simpa [smul_eq_mul] using hlt_sum
  have hupper_sum : (∑ r : Fin K, (bucketVolumeOver req predOut sched ℓ (F r) : ℝ)) ≤ 4 * V := by
    have h1R : (∑ r : Fin K, (bucketVolumeOver req predOut sched ℓ (F r) : ℝ)) ≤
        ((predBucket predOut ℓ).card : ℝ) * (memVolume s o_bar : ℝ) := by
      exact_mod_cast bucketVolumeOver_sum_disjoint_le sched F hdisj hprompt (fun i ↦ (hpred i).1)
    have h2 : ((predBucket predOut ℓ).card : ℝ) * (memVolume s o_bar : ℝ) ≤ 4 * V := by
      rw [card_predBucket_eq_sum_predCount]; push_cast; rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum (fun o ho ↦ ?_)
      have hvol4 : (memVolume s o_bar : ℝ) ≤ 4 * (memVolume s o : ℝ) := by
        exact_mod_cast memVolume_dyadic_upper_le_four_mul (Finset.mem_Icc.mp ho).1
      have hn_nn : (0 : ℝ) ≤ (predCount predOut o : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  have hK_lt_q : (K : ℝ) < q := by
    dsimp only [q]
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) * (o_bar : ℝ))]
    have h16 : 0 < 16 * α ^ 2 := by positivity
    rw [← mul_div_assoc, div_lt_iff₀ h16] at hlower_sum
    nlinarith
  linarith

/-- **Lemma `lemma:UBo2` (`robustUBApp.tex:12-50`)**: the active time span `tLast - tFirst` of
bucket `ℓ` under `MC-SF` is at most `(192 * α^2 / M) * ∑ o ∈ Icc (2^ℓ) (2^(ℓ+1)-1),
predCount predOut o * memVolume s o + 5 * (2^(ℓ+1) - 1)`. -/
theorem mcsf_bucket_span_bound_robust [Fintype ι] [LinearOrder ι] {M s ℓ : ℕ} {α : ℝ}
    {req : ι → KVRequest} {predOut : ι → ℕ}
    (harr : ∀ i : ι, (req i).arrival = 0) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hpred : ∀ i : ι,
      (req i).outputLen ≤ predOut i ∧ (predOut i : ℝ) ≤ α * ((req i).outputLen : ℝ))
    (hα : 1 ≤ α) (hM : ∀ i : ι, 2 * (s + predOut i) ≤ M)
    (hne : (predBucket predOut ℓ).Nonempty) :
    let sched := mcsfSchedule M req predOut
    let o_bar := 2 ^ (ℓ + 1) - 1
    ((bucketLastActive req predOut sched ℓ hne -
        bucketFirstStart predOut sched ℓ hne : ℕ) : ℝ) ≤
      (192 * α ^ 2 / (M : ℝ)) *
        ∑ o ∈ Finset.Icc (2 ^ ℓ) o_bar, (predCount predOut o : ℝ) * (memVolume s o : ℝ) +
        5 * (o_bar : ℝ) := by
  dsimp only
  set sched := mcsfSchedule M req predOut
  set o_bar := 2 ^ (ℓ + 1) - 1
  have hst_bnd := mcsf_bucket_start_span_bound_robust harr hprompt hpos hpred hα hM hne
  have hact_le := bucketLastActive_le_bucketLastStart_add (req := req) (sched := sched) hne
    (fun i ↦ (hpred i).1)
  have h1st := bucketFirstStart_le_bucketLastStart (sched := sched) hne
  have hdiff_R : ((bucketLastActive req predOut sched ℓ hne -
      bucketFirstStart predOut sched ℓ hne : ℕ) : ℝ) ≤
      ((bucketLastStart predOut sched ℓ hne - bucketFirstStart predOut sched ℓ hne : ℕ) : ℝ) +
        (o_bar : ℝ) := by exact_mod_cast (by omega :
    bucketLastActive req predOut sched ℓ hne - bucketFirstStart predOut sched ℓ hne ≤
      (bucketLastStart predOut sched ℓ hne - bucketFirstStart predOut sched ℓ hne) + o_bar)
  linarith

/-- Corollary of `lemma:UBo2` with leading factor `192 * α ^ 3 / M` (`robustUBApp.tex:32`). -/
theorem mcsf_bucket_span_bound_robust_cube [Fintype ι] [LinearOrder ι] {M s ℓ : ℕ} {α : ℝ}
    {req : ι → KVRequest} {predOut : ι → ℕ}
    (harr : ∀ i : ι, (req i).arrival = 0) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hpred : ∀ i : ι,
      (req i).outputLen ≤ predOut i ∧ (predOut i : ℝ) ≤ α * ((req i).outputLen : ℝ))
    (hα : 1 ≤ α) (hM : ∀ i : ι, 2 * (s + predOut i) ≤ M)
    (hne : (predBucket predOut ℓ).Nonempty) :
    let sched := mcsfSchedule M req predOut
    let o_bar := 2 ^ (ℓ + 1) - 1
    ((bucketLastActive req predOut sched ℓ hne -
        bucketFirstStart predOut sched ℓ hne : ℕ) : ℝ) ≤
      (192 * α ^ 3 / (M : ℝ)) *
        ∑ o ∈ Finset.Icc (2 ^ ℓ) o_bar, (predCount predOut o : ℝ) * (memVolume s o : ℝ) +
        5 * (o_bar : ℝ) := by
  have h2 := mcsf_bucket_span_bound_robust harr hprompt hpos hpred hα hM hne
  have hα3 : α ^ 2 ≤ α ^ 3 := by nlinarith
  have hcoeff : 192 * α ^ 2 / (M : ℝ) ≤ 192 * α ^ 3 / (M : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
  have hsum_nn : 0 ≤ ∑ o ∈ Finset.Icc (2 ^ ℓ) (2 ^ (ℓ + 1) - 1),
      (predCount predOut o : ℝ) * (memVolume s o : ℝ) :=
    Finset.sum_nonneg (fun _ _ ↦ by positivity)
  nlinarith

/-- **Lemma `lemma:UBo` (`Stochastic2.tex:121-153`)**: exact-prediction (`α = 1`) active time
span bound for bucket `ℓ` under `MC-SF`. -/
theorem mcsf_bucket_span_bound_exact [Fintype ι] [LinearOrder ι] {M s ℓ : ℕ}
    {req : ι → KVRequest}
    (harr : ∀ i : ι, (req i).arrival = 0) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hM : ∀ i : ι, 2 * (s + (req i).outputLen) ≤ M)
    (hne : (predBucket (fun i ↦ (req i).outputLen) ℓ).Nonempty) :
    let sched := mcsfSchedule M req (fun i ↦ (req i).outputLen)
    let o_bar := 2 ^ (ℓ + 1) - 1
    ((bucketLastActive req (fun i ↦ (req i).outputLen) sched ℓ hne -
        bucketFirstStart (fun i ↦ (req i).outputLen) sched ℓ hne : ℕ) : ℝ) ≤
      (192 / (M : ℝ)) *
        ∑ o ∈ Finset.Icc (2 ^ ℓ) o_bar,
          (predCount (fun i ↦ (req i).outputLen) o : ℝ) * (memVolume s o : ℝ) +
        5 * (o_bar : ℝ) := by
  have h := mcsf_bucket_span_bound_robust (predOut := fun i ↦ (req i).outputLen) (α := 1)
    harr hprompt hpos (fun _ ↦ ⟨le_rfl, by simp⟩) le_rfl hM hne
  norm_num at h ⊢; exact h

end BucketSpanBound

/-! ### Total Latency Upper Bound for `MC-SF` (`lemma:UBAlg2` and `lemma:UBAlg`) -/

section TotalLatencyUpperBound
variable {ι : Type*}

private lemma mcsf_first_nonempty_bucket_start_zero [Fintype ι] [LinearOrder ι] {M s ℓ₀ : ℕ}
    {req : ι → KVRequest} {predOut : ι → ℕ}
    (hvalid : ∀ i : ι,
      1 ≤ (req i).outputLen ∧ (req i).outputLen ≤ predOut i ∧ (req i).promptSize + predOut i ≤ M)
    (harr : ∀ i : ι, (req i).arrival = 0) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hM : ∀ i : ι, 2 * (s + predOut i) ≤ M)
    (hne₀ : (predBucket predOut ℓ₀).Nonempty)
    (hmin : ∀ ℓ < ℓ₀, predBucket predOut ℓ = ∅) :
    bucketFirstStart predOut (mcsfSchedule M req predOut) ℓ₀ hne₀ = 0 := by
  set sched := mcsfSchedule M req predOut
  set st := greedyStateBefore predOut M req predOut
  have ⟨i₀, hi₀⟩ := hne₀
  have hwait0 : i₀ ∈ waitingSet req (st 0) 0 := by
    rw [mem_waitingSet]; exact ⟨rfl, by rw [harr i₀]⟩
  have hne_sel : (mcsfSelectBatch M req predOut (st 0) 0).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hnot : i₀ ∉ mcsfSelectBatch M req predOut (st 0) 0 := by simp [hemp]
    obtain ⟨x, _, _, hxfail⟩ := mcsfSelectBatch_not_mem_imp (M := M) hwait0 hnot
    apply hxfail; intro t' _
    have hst0 : st 0 = fun _ ↦ none := rfl
    rw [hst0] at hemp
    rw [predMemStep_def, Finset.sum_eq_single x]
    · rw [hst0]; dsimp only
      rw [hemp, Finset.insert_empty]
      simp only [Finset.mem_singleton, true_and, Nat.zero_add, Nat.sub_zero]
      have hxM := hM x; rw [hprompt x]
      split_ifs
      · change s + t' ≤ M; omega
      · exact Nat.zero_le M
    · intro j _ hjx
      rw [hst0]; dsimp only
      rw [hemp, Finset.insert_empty]
      simp only [Finset.mem_singleton, hjx, false_and, ↓reduceIte]
    · intro hm; exact absurd (Finset.mem_univ x) hm
  obtain ⟨j, hj_sel⟩ := hne_sel
  have hj_start0 : sched.start j = 0 := by
    by_contra hpos_st
    obtain ⟨x, hxwait, hxle, hxfail⟩ :=
      (mcsfSchedule_started_spec hvalid j).2.2 0 (Nat.pos_of_ne_zero hpos_st) (by rw [harr j])
    have hongoing := mcsf_stateBefore_empty_feasible M req predOut 0
    rw [Finset.insert_eq_of_mem (mcsf_mem_selectBatch_of_mcsfLe hongoing hxwait hj_sel hxle)]
      at hxfail
    exact hxfail (mcsfSelectBatch_feasible hongoing)
  obtain ⟨ℓ_j, hlo_j, hhi_j⟩ := exists_dyadic_bucket (le_trans (hvalid j).1 (hvalid j).2.1)
  have hj_bu : j ∈ predBucket predOut ℓ_j := (mem_predBucket predOut ℓ_j j).mpr ⟨hlo_j, hhi_j⟩
  have hℓ₀_le : ℓ₀ ≤ ℓ_j := by
    by_contra hlt; have hemp := hmin ℓ_j (by omega); rw [hemp] at hj_bu; simp at hj_bu
  rcases eq_or_lt_of_le hℓ₀_le with rfl | hlt
  · have := bucketFirstStart_le (sched := sched) hne₀ hj_bu; omega
  · have hi₀_up := ((mem_predBucket predOut ℓ₀ i₀).mp hi₀).2
    have h1 : 2 ^ (ℓ₀ + 1) ≤ 2 ^ ℓ_j := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ 2 ^ (ℓ₀ + 1) := Nat.one_le_two_pow
    have hle : sched.start i₀ ≤ sched.start j :=
      mcsf_start_le_of_predOut_lt hvalid harr (by omega : predOut i₀ < predOut j)
    have := bucketFirstStart_le (sched := sched) hne₀ hi₀
    omega

private lemma mcsf_next_nonempty_bucket_start_le [Fintype ι] [LinearOrder ι] {M s ℓ_a ℓ_b : ℕ}
    {req : ι → KVRequest} {predOut : ι → ℕ}
    (harr : ∀ i : ι, (req i).arrival = 0) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hpred : ∀ i : ι, (req i).outputLen ≤ predOut i)
    (hM : ∀ i : ι, 2 * (s + predOut i) ≤ M)
    (hℓ_lt : ℓ_a < ℓ_b)
    (hne_a : (predBucket predOut ℓ_a).Nonempty)
    (hne_b : (predBucket predOut ℓ_b).Nonempty)
    (hgap : ∀ m, ℓ_a < m → m < ℓ_b → predBucket predOut m = ∅) :
    let sched := mcsfSchedule M req predOut
    bucketFirstStart predOut sched ℓ_b hne_b ≤
      bucketLastStart predOut sched ℓ_a hne_a + (2 ^ (ℓ_a + 1) - 1) := by
  dsimp only
  set sched := mcsfSchedule M req predOut
  set T_a := bucketLastStart predOut sched ℓ_a hne_a + (2 ^ (ℓ_a + 1) - 1)
  have hvalid : ∀ i : ι,
      1 ≤ (req i).outputLen ∧ (req i).outputLen ≤ predOut i ∧ (req i).promptSize + predOut i ≤ M :=
    fun i ↦ ⟨hpos i, hpred i, by have := hM i; rw [hprompt i]; omega⟩
  by_contra hgt
  obtain ⟨i_b, hi_b, hi_b_eq⟩ := exists_mem_predBucket_start_eq_first (sched := sched) hne_b
  obtain ⟨t', ht'_icc, hhigh⟩ := mcsfSchedule_exists_high_predMem_of_lt_start
    hvalid hprompt (by rw [hi_b_eq]; omega : T_a < sched.start i_b)
    (by rw [harr i_b]; exact Nat.zero_le T_a)
  dsimp only at hhigh; rw [Finset.mem_Icc] at ht'_icc
  have hzero_sum : (∑ j : ι with sched.start j ≤ T_a ∧
      T_a < sched.start j + (req j).outputLen ∧ sched.start j < t' ∧
      t' ≤ sched.start j + predOut j, (s + (t' - sched.start j))) = 0 := by
    refine Finset.sum_eq_zero (fun j hj ↦ ?_)
    obtain ⟨hst_le, _, _, ht'_le⟩ := (Finset.mem_filter.mp hj).2
    exfalso
    obtain ⟨ℓ_j, hlo_j, hhi_j⟩ := exists_dyadic_bucket (le_trans (hpos j) (hpred j))
    have hj_bu : j ∈ predBucket predOut ℓ_j := (mem_predBucket predOut ℓ_j j).mpr ⟨hlo_j, hhi_j⟩
    by_cases hj_big : 2 ^ ℓ_b ≤ predOut j
    · have hℓb_le : ℓ_b ≤ ℓ_j := by
        by_contra hlt
        have hpow : 2 ^ (ℓ_j + 1) ≤ 2 ^ ℓ_b := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rcases eq_or_lt_of_le hℓb_le with rfl | hlt
      · have := bucketFirstStart_le (sched := sched) hne_b hj_bu; omega
      · have hib_up := ((mem_predBucket predOut ℓ_b i_b).mp hi_b).2
        have h1 : 2 ^ (ℓ_b + 1) ≤ 2 ^ ℓ_j := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 1 ≤ 2 ^ (ℓ_b + 1) := Nat.one_le_two_pow
        have hle : sched.start i_b ≤ sched.start j :=
          mcsf_start_le_of_predOut_lt hvalid harr (by omega : predOut i_b < predOut j)
        omega
    · have hℓj_lt : ℓ_j < ℓ_b := by
        by_contra hge
        have hpow : 2 ^ ℓ_b ≤ 2 ^ ℓ_j := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hℓj_le_a : ℓ_j ≤ ℓ_a := by
        by_contra hgt_a
        have hemp := hgap ℓ_j (by omega) hℓj_lt
        rw [hemp] at hj_bu; simp at hj_bu
      have hup_le : 2 ^ (ℓ_j + 1) - 1 ≤ 2 ^ (ℓ_a + 1) - 1 :=
        Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 1
      have hst_j : sched.start j ≤ bucketLastStart predOut sched ℓ_a hne_a := by
        rcases eq_or_lt_of_le hℓj_le_a with rfl | hlt_a
        · exact le_bucketLastStart (sched := sched) hne_a hj_bu
        · have h1 : 2 ^ (ℓ_j + 1) ≤ 2 ^ ℓ_a := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 1 ≤ 2 ^ (ℓ_j + 1) := Nat.one_le_two_pow
          have hle : sched.start j ≤ bucketFirstStart predOut sched ℓ_a hne_a :=
            mcsf_smaller_bucket_start_le hvalid harr hne_a (by omega : predOut j < 2 ^ ℓ_a)
          exact le_trans hle (bucketFirstStart_le_bucketLastStart (sched := sched) hne_a)
      omega
  rw [hzero_sum, zero_add] at hhigh; have := hM i_b; omega

private lemma mcsf_bucket_lastStart_le_prefix_sum [Fintype ι] [LinearOrder ι] {M s ℓ : ℕ} {α : ℝ}
    {req : ι → KVRequest} {predOut : ι → ℕ}
    (harr : ∀ i : ι, (req i).arrival = 0) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hpred : ∀ i : ι,
      (req i).outputLen ≤ predOut i ∧ (predOut i : ℝ) ≤ α * ((req i).outputLen : ℝ))
    (hα : 1 ≤ α) (hM : ∀ i : ι, 2 * (s + predOut i) ≤ M)
    (hne : (predBucket predOut ℓ).Nonempty) :
    let sched := mcsfSchedule M req predOut
    (bucketLastStart predOut sched ℓ hne : ℝ) ≤
      ∑ ℓ' ∈ Finset.Icc 0 ℓ,
        ((192 * α ^ 2 / (M : ℝ)) * ((predBucket predOut ℓ').card : ℝ) *
          (memVolume s (2 ^ (ℓ' + 1) - 1) : ℝ) +
          5 * ((2 ^ (ℓ' + 1) - 1 : ℕ) : ℝ)) := by
  dsimp only
  set sched := mcsfSchedule M req predOut
  have hvalid : ∀ i : ι,
      1 ≤ (req i).outputLen ∧ (req i).outputLen ≤ predOut i ∧ (req i).promptSize + predOut i ≤ M :=
    fun i ↦ ⟨hpos i, (hpred i).1, by have := hM i; rw [hprompt i]; omega⟩
  induction ℓ using Nat.strong_induction_on with
  | ind k ih =>
    have hspan_k : (bucketLastStart predOut sched k hne : ℝ) ≤
        (bucketFirstStart predOut sched k hne : ℝ) +
          ((192 * α ^ 2 / (M : ℝ)) * ((predBucket predOut k).card : ℝ) *
            (memVolume s (2 ^ (k + 1) - 1) : ℝ) + 4 * ((2 ^ (k + 1) - 1 : ℕ) : ℝ)) := by
      have h1 := mcsf_bucket_start_span_bound_robust harr hprompt hpos hpred hα hM hne
      have hcast : ((bucketLastStart predOut sched k hne -
          bucketFirstStart predOut sched k hne : ℕ) : ℝ) =
          (bucketLastStart predOut sched k hne : ℝ) - (bucketFirstStart predOut sched k hne : ℝ) :=
        Nat.cast_sub (bucketFirstStart_le_bucketLastStart (sched := sched) hne)
      have hsum_le : ∑ o ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1),
          (predCount predOut o : ℝ) * (memVolume s o : ℝ) ≤
          ((predBucket predOut k).card : ℝ) * (memVolume s (2 ^ (k + 1) - 1) : ℝ) := by
        rw [card_predBucket_eq_sum_predCount]; push_cast; rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun o ho ↦ mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (memVolume_mono (Finset.mem_Icc.mp ho).2)) (Nat.cast_nonneg _))
      have hcoeff_nn : 0 ≤ 192 * α ^ 2 / (M : ℝ) := by positivity
      nlinarith
    have hsplit_k : Finset.Icc 0 k = insert k (Finset.Icc 0 (k - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    by_cases hprev : ∃ m < k, (predBucket predOut m).Nonempty
    · classical
      let prevSet : Finset ℕ := (Finset.range k).filter (fun m ↦ (predBucket predOut m).Nonempty)
      have hprev_ne : prevSet.Nonempty := by
        obtain ⟨m, hmk, hmne⟩ := hprev
        exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmk, hmne⟩⟩
      let ℓ_a : ℕ := prevSet.max' hprev_ne
      have hℓa_mem := Finset.max'_mem prevSet hprev_ne
      have hℓa_lt : ℓ_a < k := Finset.mem_range.mp (Finset.mem_filter.mp hℓa_mem).1
      have hℓa_ne : (predBucket predOut ℓ_a).Nonempty := (Finset.mem_filter.mp hℓa_mem).2
      have hgap : ∀ m, ℓ_a < m → m < k → predBucket predOut m = ∅ := by
        intro m hgt hlt; by_contra hne_m
        have hne' : (predBucket predOut m).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_m
        have := Finset.le_max' prevSet m
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hne'⟩)
        omega
      have hnextR : (bucketFirstStart predOut sched k hne : ℝ) ≤
          (bucketLastStart predOut sched ℓ_a hℓa_ne : ℝ) + ((2 ^ (ℓ_a + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast mcsf_next_nonempty_bucket_start_le harr hprompt hpos (fun i ↦ (hpred i).1)
          hM hℓa_lt hℓa_ne hne hgap
      have hih := ih ℓ_a hℓa_lt hℓa_ne
      have hpref_sub : ∑ ℓ' ∈ Finset.Icc 0 ℓ_a,
          ((192 * α ^ 2 / (M : ℝ)) * ((predBucket predOut ℓ').card : ℝ) *
            (memVolume s (2 ^ (ℓ' + 1) - 1) : ℝ) + 5 * ((2 ^ (ℓ' + 1) - 1 : ℕ) : ℝ)) ≤
          ∑ ℓ' ∈ Finset.Icc 0 (k - 1),
            ((192 * α ^ 2 / (M : ℝ)) * ((predBucket predOut ℓ').card : ℝ) *
              (memVolume s (2 ^ (ℓ' + 1) - 1) : ℝ) + 5 * ((2 ^ (ℓ' + 1) - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ Finset.mem_Icc.mpr
            ⟨Nat.zero_le m, le_trans (Finset.mem_Icc.mp hm).2 (by omega)⟩)
          (fun _ _ _ ↦ by positivity)
      have hob_le : ((2 ^ (ℓ_a + 1) - 1 : ℕ) : ℝ) ≤ ((2 ^ (k + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 1
      have hnot_k : k ∉ Finset.Icc 0 (k - 1) := by simp; omega
      rw [hsplit_k, Finset.sum_insert hnot_k]; linarith
    · push Not at hprev
      have hfirst0R : (bucketFirstStart predOut sched k hne : ℝ) = 0 := by
        exact_mod_cast mcsf_first_nonempty_bucket_start_zero hvalid harr hprompt hM hne
          (fun m hmk ↦ hprev m hmk)
      have hterm_le : ((192 * α ^ 2 / (M : ℝ)) * ((predBucket predOut k).card : ℝ) *
          (memVolume s (2 ^ (k + 1) - 1) : ℝ) + 4 * ((2 ^ (k + 1) - 1 : ℕ) : ℝ)) ≤
          ∑ ℓ' ∈ Finset.Icc 0 k,
            ((192 * α ^ 2 / (M : ℝ)) * ((predBucket predOut ℓ').card : ℝ) *
              (memVolume s (2 ^ (ℓ' + 1) - 1) : ℝ) + 5 * ((2 ^ (ℓ' + 1) - 1 : ℕ) : ℝ)) := by
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by positivity)
          (Finset.mem_Icc.mpr ⟨Nat.zero_le k, le_rfl⟩))
        linarith [show (0 : ℝ) ≤ ((2 ^ (k + 1) - 1 : ℕ) : ℝ) by positivity]
      linarith

private lemma sum_sq_le_two_mul_sum_le {S : Finset ℕ} (f : ℕ → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    (∑ o ∈ S, f o) ^ 2 ≤ 2 * ∑ o ∈ S, f o * ∑ o' ∈ S with o' ≤ o, f o' := by
  have h1 : (∑ o ∈ S, f o) ^ 2 = ∑ o ∈ S, ∑ o' ∈ S, f o * f o' := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl (fun o _ ↦ Finset.mul_sum _ _ _)
  have hsplit : ∀ o ∈ S, ∑ o' ∈ S, f o * f o' =
      (∑ o' ∈ S with o' ≤ o, f o * f o') + (∑ o' ∈ S with ¬ o' ≤ o, f o * f o') :=
    fun o _ ↦ (Finset.sum_filter_add_sum_filter_not S (fun o' ↦ o' ≤ o) (fun o' ↦ f o * f o')).symm
  have hswap : (∑ o ∈ S, ∑ o' ∈ S with ¬ o' ≤ o, f o * f o') ≤
      ∑ o ∈ S, ∑ o' ∈ S with o' ≤ o, f o * f o' := by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun o' ho' ↦ Finset.sum_le_sum (fun o ho ↦ ?_))
    by_cases h1 : o' ≤ o <;> by_cases h2 : o ≤ o'
    · simp only [h1, h2, not_true_eq_false, ↓reduceIte]; exact mul_nonneg (hf o' ho') (hf o ho)
    · simp only [h1, h2, not_true_eq_false, ↓reduceIte]; exact le_rfl
    · simp only [h1, h2, not_false_eq_true, ↓reduceIte]; exact le_of_eq (mul_comm _ _)
    · omega
  rw [h1, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have h2 : (∑ o ∈ S, f o * ∑ o' ∈ S with o' ≤ o, f o') =
      ∑ o ∈ S, ∑ o' ∈ S with o' ≤ o, f o * f o' :=
    Finset.sum_congr rfl (fun o _ ↦ Finset.mul_sum _ _ _)
  linarith

private lemma sum_dyadic_buckets_le_sum_Icc [Fintype ι] {O L : ℕ}
    (predOut : ι → ℕ) (hO : ∀ i : ι, predOut i ≤ O) (hOL : O ≤ 2 ^ (L + 1) - 1)
    {g : ℕ → ℝ} :
    (∑ ℓ ∈ Finset.Icc 0 L, ∑ o ∈ Finset.Icc (2 ^ ℓ) (2 ^ (ℓ + 1) - 1),
      (predCount predOut o : ℝ) * g o) ≤
      ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) * g o := by
  rw [← Finset.sum_biUnion (fun a _ b _ hab ↦ dyadic_Icc_pairwise_disjoint hab)]
  set U := (Finset.Icc 0 L).biUnion (fun ℓ ↦ Finset.Icc (2 ^ ℓ) (2 ^ (ℓ + 1) - 1))
  have hsub : Finset.Icc 1 O ⊆ U := by
    intro o ho
    obtain ⟨ℓ, hlo, hhi⟩ := exists_dyadic_bucket (Finset.mem_Icc.mp ho).1
    refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_Icc.mpr ⟨Nat.zero_le ℓ, ?_⟩,
      Finset.mem_Icc.mpr ⟨hlo, hhi⟩⟩
    by_contra hgt
    have hpow : 2 ^ (L + 1) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have := (Finset.mem_Icc.mp ho).2; omega
  rw [← Finset.sum_sdiff hsub]
  have hzero : ∑ o ∈ U \ Finset.Icc 1 O, (predCount predOut o : ℝ) * g o = 0 := by
    refine Finset.sum_eq_zero (fun o ho ↦ ?_)
    rw [Finset.mem_sdiff, Finset.mem_Icc] at ho
    obtain ⟨ℓ, _, ho_b⟩ := Finset.mem_biUnion.mp ho.1
    rw [Finset.mem_Icc] at ho_b
    have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    have hcnt0 : predCount predOut o = 0 := by
      rw [predCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; have := hO i; omega
    rw [hcnt0, Nat.cast_zero, zero_mul]
  rw [hzero, zero_add]

private lemma sum_dyadic_bucket_volume_le [Fintype ι] {s O L : ℕ}
    (predOut : ι → ℕ) (hO : ∀ i : ι, predOut i ≤ O) (hOL : O ≤ 2 ^ (L + 1) - 1) :
    (∑ ℓ ∈ Finset.Icc 0 L, ((predBucket predOut ℓ).card : ℝ) *
      ∑ ℓ' ∈ Finset.Icc 0 ℓ,
        ((predBucket predOut ℓ').card : ℝ) * (memVolume s (2 ^ (ℓ' + 1) - 1) : ℝ)) ≤
      8 * ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) *
        ∑ o' ∈ Finset.Icc 1 o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ) := by
  let O_b : ℕ → Finset ℕ := fun ℓ ↦ Finset.Icc (2 ^ ℓ) (2 ^ (ℓ + 1) - 1)
  have hinner_ℓ : ∀ ℓ ∈ Finset.Icc 0 L,
      ((predBucket predOut ℓ).card : ℝ) *
        ∑ ℓ' ∈ Finset.Icc 0 ℓ,
          ((predBucket predOut ℓ').card : ℝ) * (memVolume s (2 ^ (ℓ' + 1) - 1) : ℝ) ≤
      8 * ∑ o ∈ O_b ℓ, (predCount predOut o : ℝ) *
        ∑ o' ∈ Finset.Icc 1 o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ) := by
    intro ℓ _
    set V_ob : ℝ := (memVolume s (2 ^ (ℓ + 1) - 1) : ℝ)
    have hcard : ((predBucket predOut ℓ).card : ℝ) = ∑ o ∈ O_b ℓ, (predCount predOut o : ℝ) := by
      rw [card_predBucket_eq_sum_predCount]; push_cast; rfl
    have hdiag : ((predBucket predOut ℓ).card : ℝ) *
        (((predBucket predOut ℓ).card : ℝ) * V_ob) ≤
        8 * ∑ o ∈ O_b ℓ, (predCount predOut o : ℝ) *
          ∑ o' ∈ O_b ℓ with o' ≤ o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ) := by
      have hsq := sum_sq_le_two_mul_sum_le (S := O_b ℓ) (fun o ↦ (predCount predOut o : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _)
      have hvol4 : ∀ o' ∈ O_b ℓ, V_ob ≤ 4 * (memVolume s o' : ℝ) := fun o' ho' ↦ by
        dsimp only [V_ob]
        exact_mod_cast memVolume_dyadic_upper_le_four_mul (s := s) (Finset.mem_Icc.mp ho').1
      have hstep1 : ((predBucket predOut ℓ).card : ℝ) *
          (((predBucket predOut ℓ).card : ℝ) * V_ob) ≤
          2 * ∑ o ∈ O_b ℓ, (predCount predOut o : ℝ) *
            ∑ o' ∈ O_b ℓ with o' ≤ o, (predCount predOut o' : ℝ) * V_ob := by
        have hsq' : ((predBucket predOut ℓ).card : ℝ) * ((predBucket predOut ℓ).card : ℝ) ≤
            2 * ∑ o ∈ O_b ℓ, (predCount predOut o : ℝ) *
              ∑ o' ∈ O_b ℓ with o' ≤ o, (predCount predOut o' : ℝ) := by
          rw [hcard, ← sq]; exact hsq
        have hmul := mul_le_mul_of_nonneg_right hsq'
          (Nat.cast_nonneg (memVolume s (2 ^ (ℓ + 1) - 1)))
        have hdist : (2 * ∑ o ∈ O_b ℓ, (predCount predOut o : ℝ) *
            ∑ o' ∈ O_b ℓ with o' ≤ o, (predCount predOut o' : ℝ)) * V_ob =
            2 * ∑ o ∈ O_b ℓ, (predCount predOut o : ℝ) *
              ∑ o' ∈ O_b ℓ with o' ≤ o, (predCount predOut o' : ℝ) * V_ob := by
          rw [mul_assoc, Finset.sum_mul]
          refine congrArg (2 * ·) (Finset.sum_congr rfl (fun o _ ↦ ?_))
          rw [mul_assoc, Finset.sum_mul]
        nlinarith
      have hstep2 : (∑ o ∈ O_b ℓ, (predCount predOut o : ℝ) *
          ∑ o' ∈ O_b ℓ with o' ≤ o, (predCount predOut o' : ℝ) * V_ob) ≤
          4 * ∑ o ∈ O_b ℓ, (predCount predOut o : ℝ) *
            ∑ o' ∈ O_b ℓ with o' ≤ o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun o _ ↦ ?_)
        rw [← mul_assoc, mul_comm (4 : ℝ), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun o' ho' ↦ ?_)
        have := hvol4 o' (Finset.mem_filter.mp ho').1
        have hn_nn : (0 : ℝ) ≤ (predCount predOut o' : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
    by_cases hℓ0 : ℓ = 0
    · subst hℓ0; simp only [Finset.Icc_self, Finset.sum_singleton]
      refine le_trans hdiag (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun o ho ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun o' ho' ↦ ?_)
          (fun _ _ _ ↦ by positivity)) (Nat.cast_nonneg _))) (by positivity))
      rw [Finset.mem_filter, Finset.mem_Icc] at ho'; rw [Finset.mem_Icc]; omega
    · have hsplit : Finset.Icc 0 ℓ = insert ℓ (Finset.Icc 0 (ℓ - 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_ℓ : ℓ ∉ Finset.Icc 0 (ℓ - 1) := by simp; omega
      have hoff : ((predBucket predOut ℓ).card : ℝ) *
          ∑ ℓ' ∈ Finset.Icc 0 (ℓ - 1),
            ((predBucket predOut ℓ').card : ℝ) * (memVolume s (2 ^ (ℓ' + 1) - 1) : ℝ) ≤
          8 * ∑ o ∈ O_b ℓ, (predCount predOut o : ℝ) *
            ∑ ℓ' ∈ Finset.Icc 0 (ℓ - 1), ∑ o' ∈ O_b ℓ',
              (predCount predOut o' : ℝ) * (memVolume s o' : ℝ) := by
        rw [hcard, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum (fun o _ ↦ ?_)
        rw [← mul_assoc, mul_comm (8 : ℝ), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun ℓ' _ ↦ ?_)
        rw [card_predBucket_eq_sum_predCount]; push_cast; rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum (fun o' ho' ↦ ?_)
        have hvol4 : (memVolume s (2 ^ (ℓ' + 1) - 1) : ℝ) ≤ 4 * (memVolume s o' : ℝ) := by
          exact_mod_cast memVolume_dyadic_upper_le_four_mul (s := s) (Finset.mem_Icc.mp ho').1
        have hn_nn : (0 : ℝ) ≤ (predCount predOut o' : ℝ) := Nat.cast_nonneg _
        have hv_nn : (0 : ℝ) ≤ (memVolume s o' : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hcomb : ∀ o ∈ O_b ℓ,
          (∑ o' ∈ O_b ℓ with o' ≤ o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ)) +
          (∑ ℓ' ∈ Finset.Icc 0 (ℓ - 1), ∑ o' ∈ O_b ℓ',
            (predCount predOut o' : ℝ) * (memVolume s o' : ℝ)) ≤
          ∑ o' ∈ Finset.Icc 1 o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ) := by
        intro o ho; rw [Finset.mem_Icc] at ho
        rw [← Finset.sum_biUnion (fun a _ b _ hab ↦ dyadic_Icc_pairwise_disjoint hab),
          ← Finset.sum_union (Finset.disjoint_left.mpr (fun x hx1 hx2 ↦ by
            rw [Finset.mem_filter, Finset.mem_Icc] at hx1
            obtain ⟨ℓ', hℓ', hx2'⟩ := Finset.mem_biUnion.mp hx2; rw [Finset.mem_Icc] at hℓ' hx2'
            have : 2 ^ (ℓ' + 1) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) (by omega)
            have hpos' : 1 ≤ 2 ^ (ℓ' + 1) := Nat.one_le_two_pow
            omega))]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun _ _ _ ↦ by positivity)
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rw [Finset.mem_filter, Finset.mem_Icc] at hx1
          have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow; rw [Finset.mem_Icc]; omega
        · obtain ⟨ℓ', hℓ', hx2'⟩ := Finset.mem_biUnion.mp hx2; rw [Finset.mem_Icc] at hℓ' hx2'
          have h1 : 1 ≤ 2 ^ ℓ' := Nat.one_le_two_pow
          have h2 : 2 ^ (ℓ' + 1) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) (by omega)
          have h3 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
          rw [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot_ℓ, mul_add]
      calc ((predBucket predOut ℓ).card : ℝ) * (((predBucket predOut ℓ).card : ℝ) * V_ob) +
            ((predBucket predOut ℓ).card : ℝ) * ∑ ℓ' ∈ Finset.Icc 0 (ℓ - 1),
              ((predBucket predOut ℓ').card : ℝ) * (memVolume s (2 ^ (ℓ' + 1) - 1) : ℝ)
          ≤ 8 * ∑ o ∈ O_b ℓ, (predCount predOut o : ℝ) *
              ((∑ o' ∈ O_b ℓ with o' ≤ o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ)) +
               (∑ ℓ' ∈ Finset.Icc 0 (ℓ - 1), ∑ o' ∈ O_b ℓ',
                 (predCount predOut o' : ℝ) * (memVolume s o' : ℝ))) := by
            simp_rw [mul_add, Finset.sum_add_distrib]; linarith
        _ ≤ 8 * ∑ o ∈ O_b ℓ, (predCount predOut o : ℝ) *
              ∑ o' ∈ Finset.Icc 1 o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun o ho ↦
              mul_le_mul_of_nonneg_left (hcomb o ho) (Nat.cast_nonneg _))) (by positivity)
  refine le_trans (Finset.sum_le_sum hinner_ℓ) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_dyadic_buckets_le_sum_Icc predOut hO hOL) (by positivity)

private lemma sum_dyadic_bucket_upper_le [Fintype ι] {O L : ℕ}
    (predOut : ι → ℕ) (hO : ∀ i : ι, predOut i ≤ O) (hOL : O ≤ 2 ^ (L + 1) - 1) :
    (∑ ℓ ∈ Finset.Icc 0 L, ((predBucket predOut ℓ).card : ℝ) *
      ∑ ℓ' ∈ Finset.Icc 0 ℓ, ((2 ^ (ℓ' + 1) - 1 : ℕ) : ℝ)) ≤
      4 * ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) * (o : ℝ) := by
  have hgeom : ∀ ℓ : ℕ, ∑ ℓ' ∈ Finset.Icc 0 ℓ, (2 ^ (ℓ' + 1) - 1) ≤ 2 * (2 ^ (ℓ + 1) - 1) := by
    intro ℓ; induction ℓ with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 0 (m + 1) = insert (m + 1) (Finset.Icc 0 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      have h2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := pow_succ' 2 (m + 1)
      have h3 : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
  have hinner : ∀ ℓ ∈ Finset.Icc 0 L,
      ((predBucket predOut ℓ).card : ℝ) *
        ∑ ℓ' ∈ Finset.Icc 0 ℓ, ((2 ^ (ℓ' + 1) - 1 : ℕ) : ℝ) ≤
      4 * ∑ o ∈ Finset.Icc (2 ^ ℓ) (2 ^ (ℓ + 1) - 1), (predCount predOut o : ℝ) * (o : ℝ) := by
    intro ℓ _
    have hgR : (∑ ℓ' ∈ Finset.Icc 0 ℓ, ((2 ^ (ℓ' + 1) - 1 : ℕ) : ℝ)) ≤
        2 * ((2 ^ (ℓ + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hgeom ℓ
    rw [card_predBucket_eq_sum_predCount]; push_cast
    have hstep1 : (∑ o ∈ Finset.Icc (2 ^ ℓ) (2 ^ (ℓ + 1) - 1), (predCount predOut o : ℝ)) *
          ∑ ℓ' ∈ Finset.Icc 0 ℓ, ((2 ^ (ℓ' + 1) - 1 : ℕ) : ℝ) ≤
        2 * ∑ o ∈ Finset.Icc (2 ^ ℓ) (2 ^ (ℓ + 1) - 1),
          (predCount predOut o : ℝ) * ((2 ^ (ℓ + 1) - 1 : ℕ) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hgR
        (Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _) :
          0 ≤ ∑ o ∈ Finset.Icc (2 ^ ℓ) (2 ^ (ℓ + 1) - 1), (predCount predOut o : ℝ))
      have hd : (∑ o ∈ Finset.Icc (2 ^ ℓ) (2 ^ (ℓ + 1) - 1), (predCount predOut o : ℝ)) *
          (2 * ((2 ^ (ℓ + 1) - 1 : ℕ) : ℝ)) =
          2 * ∑ o ∈ Finset.Icc (2 ^ ℓ) (2 ^ (ℓ + 1) - 1),
            (predCount predOut o : ℝ) * ((2 ^ (ℓ + 1) - 1 : ℕ) : ℝ) := by
        rw [mul_comm (2 : ℝ), ← mul_assoc, Finset.sum_mul]; ring
      linarith
    have hstep2 : (∑ o ∈ Finset.Icc (2 ^ ℓ) (2 ^ (ℓ + 1) - 1),
          (predCount predOut o : ℝ) * ((2 ^ (ℓ + 1) - 1 : ℕ) : ℝ)) ≤
        2 * ∑ o ∈ Finset.Icc (2 ^ ℓ) (2 ^ (ℓ + 1) - 1), (predCount predOut o : ℝ) * (o : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun o ho ↦ ?_)
      have hup_nat : 2 ^ (ℓ + 1) - 1 ≤ 2 * o :=
        le_trans (dyadic_upper_le_two_mul_lower ℓ) (by have := (Finset.mem_Icc.mp ho).1; omega)
      have hup2 : ((2 ^ (ℓ + 1) - 1 : ℕ) : ℝ) ≤ 2 * (o : ℝ) := by exact_mod_cast hup_nat
      have hn_nn : (0 : ℝ) ≤ (predCount predOut o : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  refine le_trans (Finset.sum_le_sum hinner) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_dyadic_buckets_le_sum_Icc predOut hO hOL) (by positivity)

/-- **Lemma `lemma:UBAlg2` (`robustUBApp.tex:54-98`)**: upper bound on the total end-to-end
latency of Algorithm 1 (`MC-SF`) under multiplicative prediction errors `o_i ≤ predOut i ≤ α * o_i`
(`α ≥ 1`) when all requests arrive at `t = 0` with identical prompt size `s` and
`2 * (s + predOut i) ≤ M`. -/
theorem mcsf_totalLatency_upper_bound_robust [Fintype ι] [LinearOrder ι]
    {M s O : ℕ} {α : ℝ} {req : ι → KVRequest} {predOut : ι → ℕ}
    (harr : ∀ i : ι, (req i).arrival = 0) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hpred : ∀ i : ι,
      (req i).outputLen ≤ predOut i ∧ (predOut i : ℝ) ≤ α * ((req i).outputLen : ℝ))
    (hα : 1 ≤ α) (hM : ∀ i : ι, 2 * (s + predOut i) ≤ M) (hO : ∀ i : ι, predOut i ≤ O) :
    ((mcsfSchedule M req predOut).totalLatency req : ℝ) ≤
      (1536 * α ^ 3 / (M : ℝ)) *
        ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) *
          ∑ o' ∈ Finset.Icc 1 o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ) +
      24 * ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) * (o : ℝ) := by
  by_cases hemp_ι : IsEmpty ι
  · simp [KVSchedule.totalLatency_def]
  · rw [not_isEmpty_iff] at hemp_ι; obtain ⟨i_any⟩ := hemp_ι
    obtain ⟨L, _, hOL⟩ := exists_dyadic_bucket
      (le_trans (le_trans (hpos i_any) (hpred i_any).1) (hO i_any))
    set sched := mcsfSchedule M req predOut
    have huniv_eq : (Finset.univ : Finset ι) = (Finset.Icc 0 L).biUnion (predBucket predOut) := by
      ext i; simp only [Finset.mem_univ, true_iff, Finset.mem_biUnion]
      obtain ⟨ℓ, hlo, hhi⟩ := exists_dyadic_bucket (le_trans (hpos i) (hpred i).1)
      refine ⟨ℓ, Finset.mem_Icc.mpr ⟨Nat.zero_le ℓ, ?_⟩,
        (mem_predBucket predOut ℓ i).mpr ⟨hlo, hhi⟩⟩
      by_contra hgt
      have hpow : 2 ^ (L + 1) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      have := hO i; omega
    have hbucket_disj : Pairwise (Function.onFun Disjoint (predBucket predOut)) := by
      intro a b hab
      change Disjoint (predBucket predOut a) (predBucket predOut b)
      rw [Finset.disjoint_left]; intro i hia hib
      have ha := (mem_predBucket predOut a i).mp hia
      have hb := (mem_predBucket predOut b i).mp hib
      exact Finset.disjoint_left.mp (dyadic_Icc_pairwise_disjoint hab)
        (Finset.mem_Icc.mpr ha) (Finset.mem_Icc.mpr hb)
    have hlat_split : (sched.totalLatency req : ℝ) =
        ∑ ℓ ∈ Finset.Icc 0 L, ∑ i ∈ predBucket predOut ℓ, (sched.completion req i : ℝ) := by
      rw [KVSchedule.totalLatency_def, huniv_eq,
        Finset.sum_biUnion (fun a _ b _ hab ↦ hbucket_disj hab)]
      push_cast
      refine Finset.sum_congr rfl (fun ℓ _ ↦ Finset.sum_congr rfl (fun i _ ↦ ?_))
      rw [KVSchedule.latency_apply, harr i, Nat.sub_zero]
    have hbucket_le : ∀ ℓ ∈ Finset.Icc 0 L,
        (∑ i ∈ predBucket predOut ℓ, (sched.completion req i : ℝ)) ≤
          ((predBucket predOut ℓ).card : ℝ) *
            ∑ ℓ' ∈ Finset.Icc 0 ℓ,
              ((192 * α ^ 2 / (M : ℝ)) * ((predBucket predOut ℓ').card : ℝ) *
                (memVolume s (2 ^ (ℓ' + 1) - 1) : ℝ) +
                6 * ((2 ^ (ℓ' + 1) - 1 : ℕ) : ℝ)) := by
      intro ℓ _
      by_cases hne : (predBucket predOut ℓ).Nonempty
      · have hlast := mcsf_bucket_lastStart_le_prefix_sum harr hprompt hpos hpred hα hM hne
        have hsum1 : (∑ i ∈ predBucket predOut ℓ, (sched.completion req i : ℝ)) ≤
            ((predBucket predOut ℓ).card : ℝ) *
              ((bucketLastStart predOut sched ℓ hne : ℝ) + ((2 ^ (ℓ + 1) - 1 : ℕ) : ℝ)) := by
          refine le_trans (Finset.sum_le_sum (fun i hi ↦ ?_))
            (by rw [Finset.sum_const, nsmul_eq_mul])
          have h1 := le_bucketLastStart (sched := sched) hne hi
          have h2 := le_trans (hpred i).1 ((mem_predBucket predOut ℓ i).mp hi).2
          rw [KVSchedule.completion_apply]; exact_mod_cast Nat.add_le_add h1 h2
        have h56 : (∑ ℓ' ∈ Finset.Icc 0 ℓ,
            ((192 * α ^ 2 / (M : ℝ)) * ((predBucket predOut ℓ').card : ℝ) *
              (memVolume s (2 ^ (ℓ' + 1) - 1) : ℝ) +
              5 * ((2 ^ (ℓ' + 1) - 1 : ℕ) : ℝ))) + ((2 ^ (ℓ + 1) - 1 : ℕ) : ℝ) ≤
            ∑ ℓ' ∈ Finset.Icc 0 ℓ,
              ((192 * α ^ 2 / (M : ℝ)) * ((predBucket predOut ℓ').card : ℝ) *
                (memVolume s (2 ^ (ℓ' + 1) - 1) : ℝ) +
                6 * ((2 ^ (ℓ' + 1) - 1 : ℕ) : ℝ)) := by
          have hsplit : Finset.Icc 0 ℓ = insert ℓ (Finset.Icc 0 (ℓ - 1)) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          by_cases hℓ0 : ℓ = 0
          · subst hℓ0; simp; linarith [show (0 : ℝ) ≤ ((2 ^ 1 - 1 : ℕ) : ℝ) by positivity]
          · have hnot : ℓ ∉ Finset.Icc 0 (ℓ - 1) := by simp; omega
            rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot]
            have hsub_le : ∑ x ∈ Finset.Icc 0 (ℓ - 1),
                ((192 * α ^ 2 / (M : ℝ)) * ((predBucket predOut x).card : ℝ) *
                  (memVolume s (2 ^ (x + 1) - 1) : ℝ) + 5 * ((2 ^ (x + 1) - 1 : ℕ) : ℝ)) ≤
                ∑ x ∈ Finset.Icc 0 (ℓ - 1),
                  ((192 * α ^ 2 / (M : ℝ)) * ((predBucket predOut x).card : ℝ) *
                    (memVolume s (2 ^ (x + 1) - 1) : ℝ) + 6 * ((2 ^ (x + 1) - 1 : ℕ) : ℝ)) :=
              Finset.sum_le_sum (fun x _ ↦ by
                linarith [show (0 : ℝ) ≤ ((2 ^ (x + 1) - 1 : ℕ) : ℝ) by positivity])
            linarith
        exact le_trans hsum1 (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.sum_empty, Finset.card_empty]
        simp
    have hAB : (sched.totalLatency req : ℝ) ≤
        (192 * α ^ 2 / (M : ℝ)) *
          (∑ ℓ ∈ Finset.Icc 0 L, ((predBucket predOut ℓ).card : ℝ) *
            ∑ ℓ' ∈ Finset.Icc 0 ℓ,
              ((predBucket predOut ℓ').card : ℝ) * (memVolume s (2 ^ (ℓ' + 1) - 1) : ℝ)) +
        6 * (∑ ℓ ∈ Finset.Icc 0 L, ((predBucket predOut ℓ).card : ℝ) *
          ∑ ℓ' ∈ Finset.Icc 0 ℓ, ((2 ^ (ℓ' + 1) - 1 : ℕ) : ℝ)) := by
      rw [hlat_split]
      refine le_trans (Finset.sum_le_sum hbucket_le) (le_of_eq ?_)
      simp_rw [Finset.sum_add_distrib, mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      · have h1 : ∀ ℓ : ℕ, ((predBucket predOut ℓ).card : ℝ) *
            ∑ ℓ' ∈ Finset.Icc 0 ℓ,
              (192 * α ^ 2 / (M : ℝ)) * ((predBucket predOut ℓ').card : ℝ) *
                (memVolume s (2 ^ (ℓ' + 1) - 1) : ℝ) =
            (192 * α ^ 2 / (M : ℝ)) * (((predBucket predOut ℓ).card : ℝ) *
              ∑ ℓ' ∈ Finset.Icc 0 ℓ,
                ((predBucket predOut ℓ').card : ℝ) *
                  (memVolume s (2 ^ (ℓ' + 1) - 1) : ℝ)) := by
          intro ℓ
          simp_rw [mul_assoc, ← Finset.mul_sum]
          ring
        rw [Finset.sum_congr rfl (fun ℓ _ ↦ h1 ℓ), ← Finset.mul_sum]
      · have h2 : ∀ ℓ : ℕ, ((predBucket predOut ℓ).card : ℝ) *
            ∑ ℓ' ∈ Finset.Icc 0 ℓ, 6 * ((2 ^ (ℓ' + 1) - 1 : ℕ) : ℝ) =
            6 * (((predBucket predOut ℓ).card : ℝ) *
              ∑ ℓ' ∈ Finset.Icc 0 ℓ, ((2 ^ (ℓ' + 1) - 1 : ℕ) : ℝ)) := by
          intro ℓ
          rw [← Finset.mul_sum]
          ring
        rw [Finset.sum_congr rfl (fun ℓ _ ↦ h2 ℓ), ← Finset.mul_sum]
    have hA := sum_dyadic_bucket_volume_le (s := s) predOut hO hOL
    have hB := sum_dyadic_bucket_upper_le predOut hO hOL
    have hα3 : α ^ 2 ≤ α ^ 3 := by nlinarith
    have hcoeff : 1536 * α ^ 2 / (M : ℝ) ≤ 1536 * α ^ 3 / (M : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
    have hS1_nn : 0 ≤ ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) *
        ∑ o' ∈ Finset.Icc 1 o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ) :=
      Finset.sum_nonneg (fun _ _ ↦ by positivity)
    have hcoeff_nn : 0 ≤ 192 * α ^ 2 / (M : ℝ) := by positivity
    calc (sched.totalLatency req : ℝ)
        ≤ (192 * α ^ 2 / (M : ℝ)) *
            (8 * ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) *
              ∑ o' ∈ Finset.Icc 1 o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ)) +
          6 * (4 * ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) * (o : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_left hA hcoeff_nn]
      _ = (1536 * α ^ 2 / (M : ℝ)) *
            ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) *
              ∑ o' ∈ Finset.Icc 1 o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ) +
          24 * ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) * (o : ℝ) := by ring
      _ ≤ (1536 * α ^ 3 / (M : ℝ)) *
            ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) *
              ∑ o' ∈ Finset.Icc 1 o, (predCount predOut o' : ℝ) * (memVolume s o' : ℝ) +
          24 * ∑ o ∈ Finset.Icc 1 O, (predCount predOut o : ℝ) * (o : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right hcoeff hS1_nn]

/-- **Lemma `lemma:UBAlg` (`Stochastic2.tex:110-195`)**: exact-prediction (`α = 1`) total
end-to-end latency upper bound for Algorithm 1 (`MC-SF`). -/
theorem mcsf_totalLatency_upper_bound_exact [Fintype ι] [LinearOrder ι]
    {M s O : ℕ} {req : ι → KVRequest}
    (harr : ∀ i : ι, (req i).arrival = 0) (hprompt : ∀ i : ι, (req i).promptSize = s)
    (hpos : ∀ i : ι, 1 ≤ (req i).outputLen)
    (hM : ∀ i : ι, 2 * (s + (req i).outputLen) ≤ M)
    (hO : ∀ i : ι, (req i).outputLen ≤ O) :
    ((mcsfSchedule M req (fun i ↦ (req i).outputLen)).totalLatency req : ℝ) ≤
      (1536 / (M : ℝ)) *
        ∑ o ∈ Finset.Icc 1 O, (predCount (fun i ↦ (req i).outputLen) o : ℝ) *
          ∑ o' ∈ Finset.Icc 1 o,
            (predCount (fun i ↦ (req i).outputLen) o' : ℝ) * (memVolume s o' : ℝ) +
      24 * ∑ o ∈ Finset.Icc 1 O, (predCount (fun i ↦ (req i).outputLen) o : ℝ) * (o : ℝ) := by
  have h := mcsf_totalLatency_upper_bound_robust (predOut := fun i ↦ (req i).outputLen) (α := 1)
    harr hprompt hpos (fun _ ↦ ⟨le_rfl, by simp⟩) le_rfl hM hO
  norm_num at h ⊢; exact h

end TotalLatencyUpperBound

end Papers.arxiv_2502_07115
