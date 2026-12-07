module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyi Jiang, Hao Shi, Zhongyi Huang, Bo
   Bai, Gong Zhang, Hanxu Hou, "Generalized Simple Regenerating Codes: Trading Sub-packetization
   and Fault Tolerance", arXiv:2309.01963 (v1), https://arxiv.org/abs/2309.01963v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.LocallyRepairableCode.BlockLocality
public import Papers.arxiv_2309_01963.MultiNodeRepair
public import Papers.arxiv_2309_01963.RepairBandwidth

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Simple Regenerating Codes: Performance Comparisons (Section 3)

This module formalizes Section 3 of Jiang, Shi, Huang, Bai, Zhang, and Hou
(`arXiv:2309.01963v1`), comparing `(n, k, m, a)` Generalized Simple Regenerating Codes (GSRCs)
with Simple Regenerating Codes (SRCs), bundles of RAID array codes, optimal locally repairable
codes (optimal-LRCs), and locally MSR partial MDS (PMDS) codes:

* Storage overhead (`gsrcStorageOverheadRat`, `gsrcStorageOverhead`,
  `optimalLRCStorageOverheadRat`, `optimalLRCStorageOverhead`) and average repair bandwidth ratio
  (`locallyMSRAvgRepairBandwidthRatioRat`, `locallyMSRAvgRepairBandwidthRatio`).
* Group locality bridge (`optimalLRC_group_hasLocality`) instantiating `TauCeti.HasLocality` on
  block-diagonal codes whose local groups lie in `TauCeti.singleParityCheckCode`.
* Section 3.1 and Section 3.1.5 parameter comparisons (`sec31_src_comparison`,
  `table2_n_eq_k_add_one`, `table2_n_eq_k_add_two`).
* **Theorem 12** (`\label{th12}`, `theorem12_metrics`, `theorem12`): for
  `g * ((k' + 1) / k') > s + 1`, `(n = g(k' + 1), k = g k' - s + g, m = k', a = 1)`-GSRC achieves
  the same fault tolerance `s + 1` as `(g, k', r' = 1, s, α = 1)` optimal-LRC while achieving
  strictly lower storage overhead and strictly lower average repair bandwidth ratio.
* **Theorem 13** (`\label{th13}`, `theorem13`): under `2 ≤ r'`, `1 ≤ s ≤ k'`, `2 ≤ g`, `1 ≤ a`,
  `2 * a ≤ r'`, `(g - 1) * r' ∣ a * (g * k' - s)`, and
  `g ≥ max (2 * k' / r' + 1) ((r' + s + a) / 2)`, `(n = g(k' + r'), k = n - r' - s, m, a)`-GSRC
  has equal storage overhead to `(g, k', r', s, α = r' ^ (k' + r' - 1))` locally MSR PMDS codes,
  strictly lower sub-packetization (`< a * (3/2 + k'/r')` and `< α`), higher fault tolerance
  threshold (`r' + s + a > r' + s`), and strictly smaller repair locality (`< k' + r' - 1`).
* **Table 3**: universal parameter range verification and concrete endpoint
  witnesses for `(a = 1, n = 96, m = 4, k ∈ {81..93})`, `(a = 2, n = 112, m = 7, k ∈ {100..107})`,
  and `(a = 3, n = 300, m = 14, k ∈ {283..293})`.

## Source correspondence

* `GSRC.tex` (`arXiv:2309.01963v1`), Section 3:
  Table 1, Table 2, Theorem 12,
  Theorem 13, and Table 3.

## Formalization Notes

None for Section 3.
-/

public section

open TauCeti

namespace Papers.arxiv_2309_01963

/-! ### Performance metric definitions and LRC group locality bridge -/

section MetricsAndLocality

/-- Rational storage overhead `((m + a) * n) / (m * k)` of an `(n, k, m, a)`-GSRC. -/
@[expose] def gsrcStorageOverheadRat (n k m a : ℕ) : ℚ :=
  (((m + a) * n : ℕ) : ℚ) / ((m * k : ℕ) : ℚ)

/-- Defining formula for `gsrcStorageOverheadRat`. -/
theorem gsrcStorageOverheadRat_def (n k m a : ℕ) :
    gsrcStorageOverheadRat n k m a = (((m + a) * n : ℕ) : ℚ) / ((m * k : ℕ) : ℚ) :=
  rfl

/-- Real-valued storage overhead `((m + a) * n) / (m * k)` of an `(n, k, m, a)`-GSRC. -/
@[expose] noncomputable def gsrcStorageOverhead (n k m a : ℕ) : ℝ :=
  (((m + a) * n : ℕ) : ℝ) / ((m * k : ℕ) : ℝ)

/-- Defining formula for `gsrcStorageOverhead`. -/
theorem gsrcStorageOverhead_def (n k m a : ℕ) :
    gsrcStorageOverhead n k m a = (((m + a) * n : ℕ) : ℝ) / ((m * k : ℕ) : ℝ) :=
  rfl

/-- `gsrcStorageOverhead` is the rational cast of `gsrcStorageOverheadRat`. -/
@[simp]
theorem gsrcStorageOverhead_eq_ratCast (n k m a : ℕ) :
    (gsrcStorageOverheadRat n k m a : ℝ) = gsrcStorageOverhead n k m a := by
  simp [gsrcStorageOverheadRat_def, gsrcStorageOverhead_def]

/-- Rational storage overhead `(g * (k' + r')) / (g * k' - s)` of a `(g, k', r', s, α)`
optimal-LRC or locally MSR PMDS code. -/
@[expose] def optimalLRCStorageOverheadRat (g k' r' s : ℕ) : ℚ :=
  ((g * (k' + r') : ℕ) : ℚ) / ((g * k' - s : ℕ) : ℚ)

/-- Defining formula for `optimalLRCStorageOverheadRat`. -/
theorem optimalLRCStorageOverheadRat_def (g k' r' s : ℕ) :
    optimalLRCStorageOverheadRat g k' r' s =
      ((g * (k' + r') : ℕ) : ℚ) / ((g * k' - s : ℕ) : ℚ) :=
  rfl

/-- Real-valued storage overhead `(g * (k' + r')) / (g * k' - s)` of a `(g, k', r', s, α)`
optimal-LRC or locally MSR PMDS code. -/
@[expose] noncomputable def optimalLRCStorageOverhead (g k' r' s : ℕ) : ℝ :=
  ((g * (k' + r') : ℕ) : ℝ) / ((g * k' - s : ℕ) : ℝ)

/-- Defining formula for `optimalLRCStorageOverhead`. -/
theorem optimalLRCStorageOverhead_def (g k' r' s : ℕ) :
    optimalLRCStorageOverhead g k' r' s =
      ((g * (k' + r') : ℕ) : ℝ) / ((g * k' - s : ℕ) : ℝ) :=
  rfl

/-- `optimalLRCStorageOverhead` is the rational cast of `optimalLRCStorageOverheadRat`. -/
@[simp]
theorem optimalLRCStorageOverhead_eq_ratCast (g k' r' s : ℕ) :
    (optimalLRCStorageOverheadRat g k' r' s : ℝ) = optimalLRCStorageOverhead g k' r' s := by
  simp [optimalLRCStorageOverheadRat_def, optimalLRCStorageOverhead_def]

/-- Rational average repair bandwidth ratio `(k' + r' - 1) / (r' * (g * k' - s))` of a
`(g, k', r', s, α)` locally MSR PMDS code (or optimal-LRC when `r' = 1`). -/
@[expose] def locallyMSRAvgRepairBandwidthRatioRat (g k' r' s : ℕ) : ℚ :=
  ((k' + r' - 1 : ℕ) : ℚ) / ((r' * (g * k' - s) : ℕ) : ℚ)

/-- Defining formula for `locallyMSRAvgRepairBandwidthRatioRat`. -/
theorem locallyMSRAvgRepairBandwidthRatioRat_def (g k' r' s : ℕ) :
    locallyMSRAvgRepairBandwidthRatioRat g k' r' s =
      ((k' + r' - 1 : ℕ) : ℚ) / ((r' * (g * k' - s) : ℕ) : ℚ) :=
  rfl

/-- Specialization of `locallyMSRAvgRepairBandwidthRatioRat` to `r' = 1`: `k' / (g * k' - s)`. -/
@[simp]
theorem locallyMSRAvgRepairBandwidthRatioRat_one (g k' s : ℕ) :
    locallyMSRAvgRepairBandwidthRatioRat g k' 1 s =
      (k' : ℚ) / ((g * k' - s : ℕ) : ℚ) := by
  simp [locallyMSRAvgRepairBandwidthRatioRat_def]

/-- Real-valued average repair bandwidth ratio `(k' + r' - 1) / (r' * (g * k' - s))` of a
`(g, k', r', s, α)` locally MSR PMDS code (or optimal-LRC when `r' = 1`). -/
@[expose] noncomputable def locallyMSRAvgRepairBandwidthRatio (g k' r' s : ℕ) : ℝ :=
  ((k' + r' - 1 : ℕ) : ℝ) / ((r' * (g * k' - s) : ℕ) : ℝ)

/-- Defining formula for `locallyMSRAvgRepairBandwidthRatio`. -/
theorem locallyMSRAvgRepairBandwidthRatio_def (g k' r' s : ℕ) :
    locallyMSRAvgRepairBandwidthRatio g k' r' s =
      ((k' + r' - 1 : ℕ) : ℝ) / ((r' * (g * k' - s) : ℕ) : ℝ) :=
  rfl

/-- Specialization of `locallyMSRAvgRepairBandwidthRatio` to `r' = 1`: `k' / (g * k' - s)`. -/
@[simp]
theorem locallyMSRAvgRepairBandwidthRatio_one (g k' s : ℕ) :
    locallyMSRAvgRepairBandwidthRatio g k' 1 s =
      (k' : ℝ) / ((g * k' - s : ℕ) : ℝ) := by
  simp [locallyMSRAvgRepairBandwidthRatio_def]

/-- `locallyMSRAvgRepairBandwidthRatio` is the rational cast of
`locallyMSRAvgRepairBandwidthRatioRat`. -/
@[simp]
theorem locallyMSRAvgRepairBandwidthRatio_eq_ratCast (g k' r' s : ℕ) :
    (locallyMSRAvgRepairBandwidthRatioRat g k' r' s : ℝ) =
      locallyMSRAvgRepairBandwidthRatio g k' r' s := by
  simp [locallyMSRAvgRepairBandwidthRatioRat_def, locallyMSRAvgRepairBandwidthRatio_def]

/-- **LRC group locality bridge**: any linear code `C` on `Fin g × Fin (k' + 1)` whose restriction
to each local group `{b} × Fin (k' + 1)` lies in `TauCeti.singleParityCheckCode F (Fin (k' + 1))`
has coordinate locality `k'` in the sense of `TauCeti.HasLocality`. -/
theorem optimalLRC_group_hasLocality {F : Type*} [Ring F] {g k' : ℕ}
    (C : LinearCode F (Fin g × Fin (k' + 1)))
    (hgroup : ∀ c ∈ C, ∀ b : Fin g,
      (fun j : Fin (k' + 1) ↦ c (b, j)) ∈ singleParityCheckCode F (Fin (k' + 1))) :
    HasLocality (C : Set (Fin g × Fin (k' + 1) → F)) k' := by
  rw [LinearCode.hasLocality_iff_forall_eq_zero]
  rintro ⟨b, i⟩
  refine ⟨(Finset.univ.erase i).image (fun j : Fin (k' + 1) ↦ (b, j)), ?_, ?_, fun c hc hc0 ↦ ?_⟩
  · simp only [Finset.mem_image, Finset.mem_erase, Prod.mk.injEq, true_and]
    rintro ⟨j, ⟨hne, _⟩, rfl⟩
    exact hne rfl
  · calc
      ((Finset.univ.erase i).image (fun j : Fin (k' + 1) ↦ (b, j))).card ≤
          (Finset.univ.erase i).card := Finset.card_image_le
      _ = k' := by simp
  · have hsum : ∑ j : Fin (k' + 1), c (b, j) = 0 :=
      (mem_singleParityCheckCode F (Fin (k' + 1))).mp (hgroup c hc b)
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c (b, j)) (Finset.mem_univ i)] at hsum
    have herase : ∑ j ∈ Finset.univ.erase i, c (b, j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ hc0 (b, j) ?_
      exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
    rw [herase, add_zero] at hsum
    exact hsum

end MetricsAndLocality

/-! ### Sections 3.1 and 3.1.5: Comparisons with SRCs and Bundles of RAID Array Codes -/

section SrcAndBundleComparisons

/-- **Section 3.1 (`\label{sec:3.1}`, Table 1)**: `(n, k, a * m, a)`-GSRC has the exact same
storage overhead as `(n, k, m, 1)`-SRC, sub-packetization `a * (m + 1)`, and fault-tolerance
target `n - k + a > n - k + 1` whenever `2 ≤ a`. -/
theorem sec31_src_comparison {n k m a : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (ha : 2 ≤ a) :
    gsrcStorageOverheadRat n k (a * m) a = gsrcStorageOverheadRat n k m 1 ∧
      gsrcStorageOverhead n k (a * m) a = gsrcStorageOverhead n k m 1 ∧
      a * m + a = a * (m + 1) ∧
      n - k + 1 < n - k + a := by
  have hrat : gsrcStorageOverheadRat n k (a * m) a = gsrcStorageOverheadRat n k m 1 := by
    rw [gsrcStorageOverheadRat_def, gsrcStorageOverheadRat_def]
    have ha0 : ((a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm0 : ((m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk0 : ((k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul_num : ((a * m + a) * n : ℕ) = a * ((m + 1) * n) := by ring
    have hmul_den : ((a * m) * k : ℕ) = a * (m * k) := by ring
    rw [hmul_num, hmul_den]
    push_cast
    field_simp [ha0, hm0, hk0]
  have hreal : gsrcStorageOverhead n k (a * m) a = gsrcStorageOverhead n k m 1 := by
    have hcast := congrArg (Rat.cast : ℚ → ℝ) hrat
    simpa using hcast
  exact ⟨hrat, hreal, by ring, by omega⟩

/-- **Table 2 (`\label{tab:1.5}`, `n = k + 1` column)**: when `1 ≤ m` and `2 * m ≤ k`,
`(k + 1, k, m, 1)`-GSRC has repair locality `2 * m ≤ k`, average repair bandwidth ratio
`(m + 1) / k ≤ 1`, and node fault tolerance `2` (strictly exceeding `1` for bundles of RAID). -/
theorem table2_n_eq_k_add_one {F : Type*} [Field F] [DecidableEq F] {k m : ℕ}
    (hm : 1 ≤ m) (hmk : 2 * m ≤ k)
    {C_col : LinearCode F (Fin (k + 1))} (hmds : IsMDS C_col)
    (hfin : Module.finrank F C_col = k) (α : F) :
    let n := k + 1
    have : NeZero n := ⟨by omega⟩
    min (2 * m + 1 - 1) (n - 1) = 2 * m ∧
      2 * m ≤ n - 1 ∧
      gsrcAvgRepairBandwidthRatioRat n k m 1 = ((m + 1 : ℕ) : ℚ) / (k : ℚ) ∧
      gsrcAvgRepairBandwidthRatioRat n k m 1 ≤ 1 ∧
      HasNodeFaultTolerance (gsrcArrayCode (m := m) (a := 1) C_col α) 2 := by
  intro n
  have : NeZero n := ⟨by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hkn : k < n := by dsimp [n]; omega
  have hma : m + 1 ≤ n := by dsimp [n]; omega
  have hnk : n - k = 1 := by dsimp [n]; omega
  have hcond : (n - k + 1) * m < k + (n - k) := by
    rw [hnk]
    omega
  have hbw_eq : gsrcAvgRepairBandwidthRatioRat n k m 1 = ((m + 1 : ℕ) : ℚ) / (k : ℚ) :=
    theorem10_avg_bandwidth_ratio_rat (n := n) hk1 hm le_rfl hma
  have hbw_le : gsrcAvgRepairBandwidthRatioRat n k m 1 ≤ 1 := by
    rw [hbw_eq]
    have hk0 : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_one hk0]
    exact_mod_cast (show m + 1 ≤ k by omega)
  have hft : HasNodeFaultTolerance (gsrcArrayCode (m := m) (a := 1) C_col α) 2 := by
    have h6 := theorem6 (n := n) hk1 hkn hm hcond hmds hfin α
    have h2 : n - k + 1 = 2 := by rw [hnk]
    rwa [h2] at h6
  refine ⟨?_, hmk, hbw_eq, hbw_le, hft⟩
  dsimp [n]; omega

/-- **Table 2 (`\label{tab:1.5}`, `n = k + 2` column)**: when `1 ≤ m` and `3 * m < k + 2`,
`(k + 2, k, m, 1)`-GSRC has repair locality `2 * m < k + 1`, average repair bandwidth ratio
`(m + 1) / k ≤ 1`, and node fault tolerance `3` (strictly exceeding `2` for bundles of RAID). -/
theorem table2_n_eq_k_add_two {F : Type*} [Field F] [DecidableEq F] {k m : ℕ}
    (hm : 1 ≤ m) (hmk : 3 * m < k + 2)
    {C_col : LinearCode F (Fin (k + 2))} (hmds : IsMDS C_col)
    (hfin : Module.finrank F C_col = k) (α : F) :
    let n := k + 2
    have : NeZero n := ⟨by omega⟩
    min (2 * m + 1 - 1) (n - 1) = 2 * m ∧
      2 * m < n - 1 ∧
      gsrcAvgRepairBandwidthRatioRat n k m 1 = ((m + 1 : ℕ) : ℚ) / (k : ℚ) ∧
      gsrcAvgRepairBandwidthRatioRat n k m 1 ≤ 1 ∧
      HasNodeFaultTolerance (gsrcArrayCode (m := m) (a := 1) C_col α) 3 := by
  intro n
  have : NeZero n := ⟨by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hkn : k < n := by dsimp [n]; omega
  have hma : m + 1 ≤ n := by dsimp [n]; omega
  have hnk : n - k = 2 := by dsimp [n]; omega
  have hcond : (n - k + 1) * m < k + (n - k) := by
    rw [hnk]
    omega
  have hbw_eq : gsrcAvgRepairBandwidthRatioRat n k m 1 = ((m + 1 : ℕ) : ℚ) / (k : ℚ) :=
    theorem10_avg_bandwidth_ratio_rat (n := n) hk1 hm le_rfl hma
  have hbw_le : gsrcAvgRepairBandwidthRatioRat n k m 1 ≤ 1 := by
    rw [hbw_eq]
    have hk0 : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_one hk0]
    exact_mod_cast (show m + 1 ≤ k by omega)
  have hft : HasNodeFaultTolerance (gsrcArrayCode (m := m) (a := 1) C_col α) 3 := by
    have h6 := theorem6 (n := n) hk1 hkn hm hcond hmds hfin α
    have h3 : n - k + 1 = 3 := by rw [hnk]
    rwa [h3] at h6
  refine ⟨?_, ?_, hbw_eq, hbw_le, hft⟩
  · dsimp [n]; omega
  · dsimp [n]; omega

end SrcAndBundleComparisons

/-! ### Section 3.2: Theorem 12 (Comparison with Optimal-LRCs) -/

section Theorem12Section

private lemma theorem12_nat_ineq {g k' s : ℕ} (hg : 1 ≤ g) (hk' : 1 ≤ k') (hs : 1 ≤ s)
    (hsk : s < g * k')
    (hcond : (g : ℚ) * ((k' + 1 : ℚ) / (k' : ℚ)) > (s + 1 : ℚ)) :
    let n := g * (k' + 1)
    let k := g * k' - s + g
    1 ≤ n ∧ 1 ≤ k ∧ k < n ∧ n - k = s ∧ k' + 1 ≤ n ∧
      ((n - k) + 1) * k' < k + (n - k) := by
  intro n k
  have hn1 : 1 ≤ n := by
    dsimp [n]
    nlinarith
  have hk1 : 1 ≤ k := by
    dsimp [k]
    omega
  have hkn : k < n := by
    have hn_expand : n = g * k' + g := by dsimp [n]; ring
    dsimp [k]
    omega
  have hnk : n - k = s := by
    have hn_expand : n = g * k' + g := by dsimp [n]; ring
    dsimp [k]
    omega
  have hma : k' + 1 ≤ n := by
    dsimp [n]
    nlinarith
  have hrate : ((n - k) + 1) * k' < k + (n - k) := by
    have hk'Q : (0 : ℚ) < (k' : ℚ) := Nat.cast_pos.mpr hk'
    have hmulQ : ((s + 1 : ℚ) * (k' : ℚ)) < (g : ℚ) * ((k' + 1 : ℚ) / (k' : ℚ)) * (k' : ℚ) :=
      mul_lt_mul_of_pos_right hcond hk'Q
    have hdiv_cancel : (g : ℚ) * ((k' + 1 : ℚ) / (k' : ℚ)) * (k' : ℚ) =
        (g : ℚ) * (k' + 1 : ℚ) := by
      have hk'0 : (k' : ℚ) ≠ 0 := ne_of_gt hk'Q
      field_simp [hk'0]
    rw [hdiv_cancel] at hmulQ
    have hnat_lt : (s + 1) * k' < g * (k' + 1) := by exact_mod_cast hmulQ
    have hrhs_eq : k + s = g * (k' + 1) := by
      have hn_expand : g * (k' + 1) = g * k' + g := by ring
      dsimp [k]
      omega
    rw [hnk, hrhs_eq]
    exact hnat_lt
  exact ⟨hn1, hk1, hkn, hnk, hma, hrate⟩

/-- **Theorem 12 (`\label{th12}`, metric and threshold comparison)**: under `1 ≤ g`, `1 ≤ k'`,
`1 ≤ s`, `s < g * k'`, and `g * ((k' + 1) / k') > s + 1`, the `(n = g(k' + 1), k = g k' - s + g,
m = k', a = 1)`-GSRC satisfies the Theorem 6 high-rate threshold for fault tolerance `s + 1` and
achieves strictly lower storage overhead and strictly lower average repair bandwidth ratio (over
both `ℚ` and `ℝ`) than the `(g, k', r' = 1, s, α = 1)` optimal-LRC. -/
theorem theorem12_metrics {g k' s : ℕ} (hg : 1 ≤ g) (hk' : 1 ≤ k') (hs : 1 ≤ s)
    (hsk : s < g * k')
    (hcond : (g : ℚ) * ((k' + 1 : ℚ) / (k' : ℚ)) > (s + 1 : ℚ)) :
    let n := g * (k' + 1)
    let k := g * k' - s + g
    let m := k'
    have : NeZero n := ⟨by dsimp [n]; nlinarith⟩
    ((n - k) + 1) * m < k + (n - k) ∧
      gsrcStorageOverheadRat n k m 1 < optimalLRCStorageOverheadRat g k' 1 s ∧
      gsrcStorageOverhead n k m 1 < optimalLRCStorageOverhead g k' 1 s ∧
      gsrcAvgRepairBandwidthRatioRat n k m 1 < locallyMSRAvgRepairBandwidthRatioRat g k' 1 s ∧
      gsrcAvgRepairBandwidthRatio n k m 1 < locallyMSRAvgRepairBandwidthRatio g k' 1 s := by
  intro n k m
  obtain ⟨hn1, hk1, _, hnk, hma, hrate⟩ := theorem12_nat_ineq hg hk' hs hsk hcond
  have : NeZero n := ⟨Nat.ne_of_gt hn1⟩
  have hnQ : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn1
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk1
  have hk'Q : (0 : ℚ) < (k' : ℚ) := Nat.cast_pos.mpr hk'
  have hgks_pos : 0 < g * k' - s := by omega
  have hgksQ : (0 : ℚ) < ((g * k' - s : ℕ) : ℚ) := Nat.cast_pos.mpr hgks_pos
  have hk_eqQ : (k : ℚ) = ((g * k' - s : ℕ) : ℚ) + (g : ℚ) := by
    dsimp [k]
    push_cast
    ring
  have hcross : (((k' + 1 : ℕ) : ℚ)) * ((g * k' - s : ℕ) : ℚ) < (k' : ℚ) * (k : ℚ) := by
    rw [hk_eqQ]
    have hsQ : (0 : ℚ) < (s : ℚ) := Nat.cast_pos.mpr hs
    have hgk_eq : ((g * k' - s : ℕ) : ℚ) + (s : ℚ) = (g : ℚ) * (k' : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel hsk.le
    push_cast
    nlinarith
  have hso_rat : gsrcStorageOverheadRat n k m 1 < optimalLRCStorageOverheadRat g k' 1 s := by
    rw [gsrcStorageOverheadRat_def, optimalLRCStorageOverheadRat_def]
    dsimp [m]
    have hden1 : (0 : ℚ) < ((k' * k : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos hk' hk1)
    rw [div_lt_div_iff₀ hden1 hgksQ]
    have hn_eq : ((g * (k' + 1) : ℕ) : ℚ) = (n : ℚ) := rfl
    rw [hn_eq]
    have hlhs : (((k' + 1) * n : ℕ) : ℚ) * ((g * k' - s : ℕ) : ℚ) =
        (n : ℚ) * (((k' + 1 : ℕ) : ℚ) * ((g * k' - s : ℕ) : ℚ)) := by
      push_cast; ring
    have hrhs : (n : ℚ) * ((k' * k : ℕ) : ℚ) = (n : ℚ) * ((k' : ℚ) * (k : ℚ)) := by
      push_cast; ring
    rw [hlhs, hrhs]
    exact mul_lt_mul_of_pos_left hcross hnQ
  have hso_real : gsrcStorageOverhead n k m 1 < optimalLRCStorageOverhead g k' 1 s := by
    rw [← gsrcStorageOverhead_eq_ratCast, ← optimalLRCStorageOverhead_eq_ratCast]
    exact_mod_cast hso_rat
  have hbw_rat :
      gsrcAvgRepairBandwidthRatioRat n k m 1 < locallyMSRAvgRepairBandwidthRatioRat g k' 1 s := by
    rw [theorem10_avg_bandwidth_ratio_rat (n := n) hk1 hk' le_rfl hma,
      locallyMSRAvgRepairBandwidthRatioRat_one, div_lt_div_iff₀ hkQ hgksQ]
    exact hcross
  have hbw_real :
      gsrcAvgRepairBandwidthRatio n k m 1 < locallyMSRAvgRepairBandwidthRatio g k' 1 s := by
    rw [theorem10_avg_bandwidth_ratio (n := n) hk1 hk' le_rfl hma,
      locallyMSRAvgRepairBandwidthRatio_one]
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hgksR : (0 : ℝ) < ((g * k' - s : ℕ) : ℝ) := Nat.cast_pos.mpr hgks_pos
    rw [div_lt_div_iff₀ hkR hgksR]
    exact_mod_cast hcross
  exact ⟨hrate, hso_rat, hso_real, hbw_rat, hbw_real⟩

/-- **Theorem 12 (`\label{th12}`, L578–606)**: under `1 ≤ g`, `1 ≤ k'`, `1 ≤ s`, `s < g * k'`, and
`g * ((k' + 1) / k') > s + 1`, for any `(n, k)` MDS column code `C_col` and `α : F`, the
`(n = g(k' + 1), k = g k' - s + g, m = k', a = 1)`-GSRC has node fault tolerance `s + 1` (matching
the `(g, k', r' = 1, s, α = 1)` optimal-LRC), strictly lower storage overhead, and strictly lower
average repair bandwidth ratio. -/
theorem theorem12 {F : Type*} [Field F] [DecidableEq F] {g k' s : ℕ}
    (hg : 1 ≤ g) (hk' : 1 ≤ k') (hs : 1 ≤ s) (hsk : s < g * k')
    (hcond : (g : ℚ) * ((k' + 1 : ℚ) / (k' : ℚ)) > (s + 1 : ℚ))
    {C_col : LinearCode F (Fin (g * (k' + 1)))}
    (hmds : IsMDS C_col) (hfin : Module.finrank F C_col = g * k' - s + g) (α : F) :
    let n := g * (k' + 1)
    let k := g * k' - s + g
    let m := k'
    have : NeZero n := ⟨by dsimp [n]; nlinarith⟩
    HasNodeFaultTolerance (gsrcArrayCode (m := m) (a := 1) C_col α) (s + 1) ∧
      gsrcStorageOverheadRat n k m 1 < optimalLRCStorageOverheadRat g k' 1 s ∧
      gsrcStorageOverhead n k m 1 < optimalLRCStorageOverhead g k' 1 s ∧
      gsrcAvgRepairBandwidthRatioRat n k m 1 < locallyMSRAvgRepairBandwidthRatioRat g k' 1 s ∧
      gsrcAvgRepairBandwidthRatio n k m 1 < locallyMSRAvgRepairBandwidthRatio g k' 1 s := by
  intro n k m
  obtain ⟨hn1, hk1, hkn, hnk, _, hrate⟩ := theorem12_nat_ineq hg hk' hs hsk hcond
  have : NeZero n := ⟨Nat.ne_of_gt hn1⟩
  obtain ⟨_, hso_rat, hso_real, hbw_rat, hbw_real⟩ :=
    theorem12_metrics hg hk' hs hsk hcond
  have hft : HasNodeFaultTolerance (gsrcArrayCode (m := m) (a := 1) C_col α) (s + 1) := by
    have h6 := theorem6 (n := n) hk1 hkn hk' hrate hmds hfin α
    have hsub : n - k + 1 = s + 1 := by omega
    rwa [hsub] at h6
  exact ⟨hft, hso_rat, hso_real, hbw_rat, hbw_real⟩

end Theorem12Section

/-! ### Section 3.2: Theorem 13 (Comparison with Locally MSR PMDS Codes) -/

section Theorem13Section

private lemma theorem13_nat_bounds {g k' r' s a : ℕ}
    (hr' : 2 ≤ r') (hs : 1 ≤ s) (hsk' : s ≤ k') (hg2 : 2 ≤ g) (ha : 1 ≤ a) (har' : 2 * a ≤ r')
    (hdvd : (g - 1) * r' ∣ a * (g * k' - s))
    (hg_ge : (g : ℚ) ≥ max ((2 * k' : ℚ) / (r' : ℚ) + 1) ((r' + s + a : ℚ) / 2)) :
    let n := g * (k' + r')
    let k := n - r' - s
    let m := (a * (g * k' - s)) / ((g - 1) * r')
    1 ≤ n ∧ 1 ≤ k ∧ k < n ∧ n - k = r' + s ∧ 1 ≤ m ∧ m + a ≤ n ∧
      2 * k' ≤ (g - 1) * r' ∧ r' + s + a ≤ 2 * g ∧
      m * ((g - 1) * r') = a * (g * k' - s) ∧
      k = (g * k' - s) + (g - 1) * r' := by
  intro n k m
  have hk'1 : 1 ≤ k' := by omega
  have hn_ge : 2 * (k' + r') ≤ n := Nat.mul_le_mul_right (k' + r') hg2
  have hn1 : 1 ≤ n := by omega
  have hsgk' : s < g * k' := by nlinarith
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hkn : k < n := by dsimp [k]; omega
  have hnk : n - k = r' + s := by dsimp [k]; omega
  have hm_mul : m * ((g - 1) * r') = a * (g * k' - s) := Nat.div_mul_cancel hdvd
  have hm1 : 1 ≤ m := by
    have hpos_rhs : 1 ≤ a * (g * k' - s) := Nat.mul_pos ha (by omega)
    rcases Nat.eq_zero_or_pos m with hmz | hm_pos
    · rw [hmz, zero_mul] at hm_mul
      omega
    · exact hm_pos
  have h2k' : 2 * k' ≤ (g - 1) * r' := by
    have h1 : (2 * k' : ℚ) / (r' : ℚ) + 1 ≤ (g : ℚ) :=
      le_trans (le_max_left _ _) hg_ge
    have hr'Q : (0 : ℚ) < (r' : ℚ) := Nat.cast_pos.mpr (by omega)
    have h2 : ((2 * k' : ℚ) / (r' : ℚ) + 1) * (r' : ℚ) ≤ (g : ℚ) * (r' : ℚ) :=
      mul_le_mul_of_nonneg_right h1 hr'Q.le
    have hr'0 : (r' : ℚ) ≠ 0 := ne_of_gt hr'Q
    have h3 : ((2 * k' : ℚ) / (r' : ℚ) + 1) * (r' : ℚ) = 2 * (k' : ℚ) + (r' : ℚ) := by
      field_simp [hr'0]
    rw [h3] at h2
    have hnat : 2 * k' + r' ≤ g * r' := by exact_mod_cast h2
    have hgr' : g * r' = (g - 1) * r' + r' := by
      calc
        g * r' = ((g - 1) + 1) * r' := by rw [Nat.sub_add_cancel (by omega : 1 ≤ g)]
        _ = (g - 1) * r' + r' := by ring
    omega
  have hrsa : r' + s + a ≤ 2 * g := by
    have h1 : (r' + s + a : ℚ) / 2 ≤ (g : ℚ) :=
      le_trans (le_max_right _ _) hg_ge
    have h2 : (r' + s + a : ℚ) ≤ (g : ℚ) * 2 := (div_le_iff₀ (by norm_num)).mp h1
    have h2' : r' + s + a ≤ g * 2 := by exact_mod_cast h2
    omega
  have hk_decomp : k = (g * k' - s) + (g - 1) * r' := by
    have hn_expand : n = g * k' + ((g - 1) * r' + r') := by
      calc
        n = g * (k' + r') := rfl
        _ = g * k' + g * r' := by ring
        _ = g * k' + (((g - 1) + 1) * r') := by rw [Nat.sub_add_cancel (by omega : 1 ≤ g)]
        _ = g * k' + ((g - 1) * r' + r') := by ring
    dsimp [k]
    omega
  have hma : m + a ≤ n := by
    have hlt1 : m * ((g - 1) * r') < a * (g * k') := by
      rw [hm_mul]
      exact Nat.mul_lt_mul_of_pos_left (by omega) ha
    have hgk_split : g * k' = (g - 1) * k' + k' := by
      calc
        g * k' = ((g - 1) + 1) * k' := by rw [Nat.sub_add_cancel (by omega : 1 ≤ g)]
        _ = (g - 1) * k' + k' := by ring
    have h2m : 2 * m * ((g - 1) * r') < a * (g - 1) * (2 * k' + r') := by
      calc
        2 * m * ((g - 1) * r') = 2 * (m * ((g - 1) * r')) := by ring
        _ < 2 * (a * (g * k')) := Nat.mul_lt_mul_of_pos_left hlt1 (by omega)
        _ = 2 * a * (g - 1) * k' + a * (2 * k') := by rw [hgk_split]; ring
        _ ≤ 2 * a * (g - 1) * k' + a * ((g - 1) * r') :=
          Nat.add_le_add_left (Nat.mul_le_mul_left a h2k') _
        _ = a * (g - 1) * (2 * k' + r') := by ring
    have h2m' : 2 * m * r' < a * (2 * k' + r') := by
      have hg1_pos : 0 < g - 1 := by omega
      have hrew1 : 2 * m * ((g - 1) * r') = (g - 1) * (2 * m * r') := by ring
      have hrew2 : a * (g - 1) * (2 * k' + r') = (g - 1) * (a * (2 * k' + r')) := by ring
      rw [hrew1, hrew2] at h2m
      exact Nat.lt_of_mul_lt_mul_left h2m
    have h4ma : 4 * (m + a) * r' < r' * (2 * k' + 3 * r') := by
      calc
        4 * (m + a) * r' = 2 * (2 * m * r') + 4 * a * r' := by ring
        _ < 2 * (a * (2 * k' + r')) + 4 * a * r' :=
          Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h2m' (by omega)) _
        _ = (2 * a) * (2 * k' + 3 * r') := by ring
        _ ≤ r' * (2 * k' + 3 * r') := Nat.mul_le_mul_right _ har'
    have h4ma' : 4 * (m + a) < 2 * k' + 3 * r' := by
      have hrew : 4 * (m + a) * r' = r' * (4 * (m + a)) := by ring
      rw [hrew] at h4ma
      exact Nat.lt_of_mul_lt_mul_left h4ma
    omega
  exact ⟨hn1, hk1, hkn, hnk, hm1, hma, h2k', hrsa, hm_mul, hk_decomp⟩

private lemma two_k_add_three_r_le_four_pow {k' r' : ℕ} (hk' : 1 ≤ k') (hr' : 2 ≤ r') :
    2 * k' + 3 * r' ≤ 4 * r' ^ (k' + r' - 1) := by
  set d := k' + r' - 1
  have hd2 : 2 ≤ d := by dsimp [d]; omega
  set t := d - 2
  have hd_eq : d = t + 2 := by dsimp [t]; omega
  have ht_pow : t + 1 ≤ r' ^ t := by
    have h1 : t + 1 ≤ 2 ^ t := Nat.succ_le_of_lt Nat.lt_two_pow_self
    exact h1.trans (Nat.pow_le_pow_left (by omega : 2 ≤ r') t)
  have hpow_ge : 8 * r' * (t + 1) ≤ 4 * r' ^ d := by
    rw [hd_eq, pow_add, pow_two]
    calc
      8 * r' * (t + 1) = 4 * (r' * (2 * (t + 1))) := by ring
      _ ≤ 4 * (r' * (r' * r' ^ t)) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left r' (Nat.mul_le_mul hr' ht_pow))
      _ = 4 * (r' ^ t * (r' * r')) := by ring
  have hlin : 2 * k' + 3 * r' ≤ 8 * r' * (t + 1) := by
    have hk'r' : k' + r' = t + 3 := by dsimp [t, d] at *; omega
    have hmul_t : 16 * t ≤ 8 * r' * t := by
      calc
        16 * t = (8 * 2) * t := by ring
        _ ≤ (8 * r') * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_left 8 hr')
    have hmul_add : 8 * r' * (t + 1) = 8 * r' * t + 8 * r' := by ring
    omega
  exact hlin.trans hpow_ge

/-- **Theorem 13 (`\label{th13}`, L608–664)**: under `2 ≤ r'`, `1 ≤ s`, `s ≤ k'`, `2 ≤ g`,
`1 ≤ a`, `2 * a ≤ r'`, `(g - 1) * r' ∣ a * (g * k' - s)`, and
`(g : ℚ) ≥ max ((2 * k' : ℚ) / (r' : ℚ) + 1) ((r' + s + a : ℚ) / 2)`, setting
`n = g * (k' + r')`, `k = n - r' - s`, `m = (a * (g * k' - s)) / ((g - 1) * r')`, and
`α_msr = r' ^ (k' + r' - 1)` establishes all four comparison properties against
`(g, k', r', s, α_msr)` locally MSR PMDS codes:
1. Equal storage overhead (`ℚ` and `ℝ`);
2. Sub-packetization `m + a < a * (3 / 2 + k' / r')` (`ℚ` and `ℝ`) and `m + a < α_msr`;
3. High-rate fault-tolerance threshold `((n - k) + a) * max m (a - 1) < k + (n - k)` with
   `n - k + a = r' + s + a > r' + s`;
4. Strictly smaller repair locality `min (2 * m + a - 1) (n - 1) < k' + r' - 1`. -/
theorem theorem13 {g k' r' s a : ℕ}
    (hr' : 2 ≤ r') (hs : 1 ≤ s) (hsk' : s ≤ k') (hg2 : 2 ≤ g) (ha : 1 ≤ a) (har' : 2 * a ≤ r')
    (hdvd : (g - 1) * r' ∣ a * (g * k' - s))
    (hg_ge : (g : ℚ) ≥ max ((2 * k' : ℚ) / (r' : ℚ) + 1) ((r' + s + a : ℚ) / 2)) :
    let n := g * (k' + r')
    let k := n - r' - s
    let m := (a * (g * k' - s)) / ((g - 1) * r')
    let α_msr := r' ^ (k' + r' - 1)
    have : NeZero n := ⟨by dsimp [n]; nlinarith⟩
    (gsrcStorageOverheadRat n k m a = optimalLRCStorageOverheadRat g k' r' s ∧
      gsrcStorageOverhead n k m a = optimalLRCStorageOverhead g k' r' s) ∧
    (((m + a : ℕ) : ℚ) < (a : ℚ) * (3 / 2 + (k' : ℚ) / (r' : ℚ)) ∧
      ((m + a : ℕ) : ℝ) < (a : ℝ) * (3 / 2 + (k' : ℝ) / (r' : ℝ)) ∧
      m + a < α_msr) ∧
    (((n - k) + a) * max m (a - 1) < k + (n - k) ∧
      n - k + a = r' + s + a ∧
      r' + s < r' + s + a) ∧
    (min (2 * m + a - 1) (n - 1) < k' + r' - 1 ∧
      2 * m + a - 1 < k' + r' - 1) := by
  intro n k m α_msr
  obtain ⟨hn1, hk1, _, hnk, hm1, _, h2k', hrsa, hm_mul, hk_decomp⟩ :=
    theorem13_nat_bounds hr' hs hsk' hg2 ha har' hdvd hg_ge
  have : NeZero n := ⟨Nat.ne_of_gt hn1⟩
  have hk'1 : 1 ≤ k' := by omega
  have hsgk' : s < g * k' := by nlinarith
  have hgks_pos : 0 < g * k' - s := by omega
  have hgk_split : g * k' = (g - 1) * k' + k' := by
    calc
      g * k' = ((g - 1) + 1) * k' := by rw [Nat.sub_add_cancel (by omega : 1 ≤ g)]
      _ = (g - 1) * k' + k' := by ring
  have hso_rat : gsrcStorageOverheadRat n k m a = optimalLRCStorageOverheadRat g k' r' s := by
    rw [gsrcStorageOverheadRat_def, optimalLRCStorageOverheadRat_def]
    have hden1 : ((m * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hm1 hk1))
    have hden2 : ((g * k' - s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hgks_pos)
    rw [div_eq_div_iff hden1 hden2]
    have hcross_nat : (m + a) * n * (g * k' - s) = g * (k' + r') * (m * k) := by
      have hn_def : n = g * (k' + r') := rfl
      have hk_def : k = g * (k' + r') - r' - s := rfl
      rw [hn_def]
      calc
        (m + a) * (g * (k' + r')) * (g * k' - s) =
            g * (k' + r') * (m * (g * k' - s) + a * (g * k' - s)) := by ring
        _ = g * (k' + r') * (m * (g * k' - s) + m * ((g - 1) * r')) := by rw [hm_mul]
        _ = g * (k' + r') * (m * ((g * k' - s) + (g - 1) * r')) := by ring
        _ = g * (k' + r') * (m * k) := by rw [hk_def, hk_decomp]
    exact_mod_cast hcross_nat
  have hso_real : gsrcStorageOverhead n k m a = optimalLRCStorageOverhead g k' r' s := by
    rw [← gsrcStorageOverhead_eq_ratCast, ← optimalLRCStorageOverhead_eq_ratCast, hso_rat]
  have hlt_m_mul : m * ((g - 1) * r') < a * (g * k') := by
    rw [hm_mul]
    exact Nat.mul_lt_mul_of_pos_left (by omega) ha
  have hsubpkt_nat : 2 * (m + a) * ((g - 1) * r') < a * (3 * r' + 2 * k') * (g - 1) := by
    calc
      2 * (m + a) * ((g - 1) * r') = 2 * (m * ((g - 1) * r')) + 2 * a * ((g - 1) * r') := by ring
      _ < 2 * (a * (g * k')) + 2 * a * ((g - 1) * r') :=
        Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hlt_m_mul (by omega)) _
      _ = 2 * a * (g - 1) * k' + a * (2 * k') + 2 * a * (g - 1) * r' := by
        rw [hgk_split]; ring
      _ ≤ 2 * a * (g - 1) * k' + a * ((g - 1) * r') + 2 * a * (g - 1) * r' :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left a h2k') _) _
      _ = a * (3 * r' + 2 * k') * (g - 1) := by ring
  have hsubpkt_rat : ((m + a : ℕ) : ℚ) < (a : ℚ) * (3 / 2 + (k' : ℚ) / (r' : ℚ)) := by
    have hg1Q : (0 : ℚ) < ((g - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hr'Q : (0 : ℚ) < (r' : ℚ) := Nat.cast_pos.mpr (by omega)
    have hr'0 : (r' : ℚ) ≠ 0 := ne_of_gt hr'Q
    have hg10 : ((g - 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hg1Q
    have hq : (2 : ℚ) * ((m + a : ℕ) : ℚ) * (((g - 1 : ℕ) : ℚ) * (r' : ℚ)) <
        (a : ℚ) * (3 * (r' : ℚ) + 2 * (k' : ℚ)) * ((g - 1 : ℕ) : ℚ) := by
      exact_mod_cast hsubpkt_nat
    have hmul_pos : (0 : ℚ) < 2 * (((g - 1 : ℕ) : ℚ) * (r' : ℚ)) := by positivity
    have hdiv : ((m + a : ℕ) : ℚ) <
        ((a : ℚ) * (3 * (r' : ℚ) + 2 * (k' : ℚ)) * ((g - 1 : ℕ) : ℚ)) /
          (2 * (((g - 1 : ℕ) : ℚ) * (r' : ℚ))) := by
      rw [lt_div_iff₀ hmul_pos]
      linarith
    have hrhs_eq :
        ((a : ℚ) * (3 * (r' : ℚ) + 2 * (k' : ℚ)) * ((g - 1 : ℕ) : ℚ)) /
          (2 * (((g - 1 : ℕ) : ℚ) * (r' : ℚ))) =
        (a : ℚ) * (3 / 2 + (k' : ℚ) / (r' : ℚ)) := by
      field_simp [hr'0, hg10]
    rwa [hrhs_eq] at hdiv
  have hsubpkt_real : ((m + a : ℕ) : ℝ) < (a : ℝ) * (3 / 2 + (k' : ℝ) / (r' : ℝ)) := by
    have hcast :
        Rat.cast (K := ℝ) ((m + a : ℕ) : ℚ) <
          Rat.cast (K := ℝ) ((a : ℚ) * (3 / 2 + (k' : ℚ) / (r' : ℚ))) :=
      (Rat.cast_lt (K := ℝ)).mpr hsubpkt_rat
    simpa using hcast
  have hsubpkt_msr : m + a < α_msr := by
    have hg1_pos : 0 < g - 1 := by omega
    have hcancel_g1 : 2 * (m + a) * r' < a * (3 * r' + 2 * k') := by
      have hrew1 : 2 * (m + a) * ((g - 1) * r') = (g - 1) * (2 * (m + a) * r') := by ring
      have hrew2 : a * (3 * r' + 2 * k') * (g - 1) = (g - 1) * (a * (3 * r' + 2 * k')) := by ring
      rw [hrew1, hrew2] at hsubpkt_nat
      exact Nat.lt_of_mul_lt_mul_left hsubpkt_nat
    have h4ma : r' * (4 * (m + a)) < r' * (2 * k' + 3 * r') := by
      calc
        r' * (4 * (m + a)) = 2 * (2 * (m + a) * r') := by ring
        _ < 2 * (a * (3 * r' + 2 * k')) := Nat.mul_lt_mul_of_pos_left hcancel_g1 (by omega)
        _ = (2 * a) * (2 * k' + 3 * r') := by ring
        _ ≤ r' * (2 * k' + 3 * r') := Nat.mul_le_mul_right _ har'
    have h4lt : 4 * (m + a) < 2 * k' + 3 * r' := Nat.lt_of_mul_lt_mul_left h4ma
    have hpow := two_k_add_three_r_le_four_pow hk'1 hr'
    dsimp [α_msr]
    omega
  have hft_branch1 : (r' + s + a) * m < g * (k' + r') := by
    have hgk_lt : g * k' < (g - 1) * (k' + r') := by
      have h1 : k' < 2 * k' := by omega
      calc
        g * k' = (g - 1) * k' + k' := hgk_split
        _ < (g - 1) * k' + 2 * k' := Nat.add_lt_add_left h1 _
        _ ≤ (g - 1) * k' + (g - 1) * r' := Nat.add_le_add_left h2k' _
        _ = (g - 1) * (k' + r') := by ring
    have hmul_pos : 0 < 2 * ((g - 1) * r') := by
      have : 0 < g - 1 := by omega
      positivity
    have hbig : (2 * ((g - 1) * r')) * ((r' + s + a) * m) <
        (2 * ((g - 1) * r')) * (g * (k' + r')) := by
      calc
        (2 * ((g - 1) * r')) * ((r' + s + a) * m) =
            2 * (r' + s + a) * (m * ((g - 1) * r')) := by ring
        _ < 2 * (r' + s + a) * (a * (g * k')) :=
          Nat.mul_lt_mul_of_pos_left hlt_m_mul (by omega)
        _ = (r' + s + a) * (2 * a) * (g * k') := by ring
        _ ≤ (2 * g) * r' * (g * k') :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hrsa har')
        _ < (2 * g) * r' * ((g - 1) * (k' + r')) :=
          Nat.mul_lt_mul_of_pos_left hgk_lt (by positivity)
        _ = (2 * ((g - 1) * r')) * (g * (k' + r')) := by ring
    exact Nat.lt_of_mul_lt_mul_left hbig
  have hft_branch2 : (r' + s + a) * (a - 1) < g * (k' + r') := by
    rcases Nat.eq_or_lt_of_le ha with rfl | ha2
    · simp only [Nat.sub_self, mul_zero]
      exact hn1
    · have h2a2 : 2 * (a - 1) < k' + r' := by omega
      have hbig : 2 * ((r' + s + a) * (a - 1)) < 2 * (g * (k' + r')) := by
        calc
          2 * ((r' + s + a) * (a - 1)) = (r' + s + a) * (2 * (a - 1)) := by ring
          _ ≤ (2 * g) * (2 * (a - 1)) := Nat.mul_le_mul_right _ hrsa
          _ < (2 * g) * (k' + r') := Nat.mul_lt_mul_of_pos_left h2a2 (by omega)
          _ = 2 * (g * (k' + r')) := by ring
      omega
  have hft_cond : ((n - k) + a) * max m (a - 1) < k + (n - k) := by
    have hrhs_eq : k + (r' + s) = g * (k' + r') := by dsimp [n, k]; omega
    rw [hnk, hrhs_eq]
    rcases le_total m (a - 1) with hle | hle
    · rw [max_eq_right hle]
      exact hft_branch2
    · rw [max_eq_left hle]
      exact hft_branch1
  have hloc_strict : 2 * m + a - 1 < k' + r' - 1 := by
    have hbig_r' : (2 * (g - 1) * r') * (2 * m + a) < (2 * (g - 1) * r') * (k' + r') := by
      calc
        (2 * (g - 1) * r') * (2 * m + a) =
            4 * (m * ((g - 1) * r')) + (2 * a) * ((g - 1) * r') := by ring
        _ < 4 * (a * (g * k')) + (2 * a) * ((g - 1) * r') :=
          Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hlt_m_mul (by omega)) _
        _ = 4 * a * (g - 1) * k' + (2 * a) * (2 * k') + (2 * a) * ((g - 1) * r') := by
          rw [hgk_split]; ring
        _ ≤ 4 * a * (g - 1) * k' + (2 * a) * ((g - 1) * r') + (2 * a) * ((g - 1) * r') :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * a) h2k') _) _
        _ = (2 * a) * (2 * (g - 1) * (k' + r')) := by ring
        _ ≤ r' * (2 * (g - 1) * (k' + r')) := Nat.mul_le_mul_right _ har'
        _ = (2 * (g - 1) * r') * (k' + r') := by ring
    have h2ma_lt : 2 * m + a < k' + r' :=
      Nat.lt_of_mul_lt_mul_left hbig_r'
    omega
  refine ⟨⟨hso_rat, hso_real⟩, ⟨hsubpkt_rat, hsubpkt_real, hsubpkt_msr⟩,
    ⟨hft_cond, by omega, by omega⟩, ⟨lt_of_le_of_lt (Nat.min_le_left _ _) hloc_strict, hloc_strict⟩⟩

end Theorem13Section

/-! ### Table 3: Supported Parameter Families and Concrete Witnesses -/

section Table3Witnesses

/-- **Table 3 (`\label{tab:2.5}`, Row 1, `a = 1, n = 96, m = 4, k ∈ {81, ..., 93}`)**: for every
`k` with `81 ≤ k ≤ 93`, `(96, k, 4, 1)`-GSRC satisfies the Theorem 6 fault-tolerance threshold
`(96 - k + 1) * 4 < 96`, achieving node fault tolerance `97 - k` for any `(96, k)` MDS column
code `C_col`. -/
theorem table3_row1_valid {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (hk_lo : 81 ≤ k) (hk_hi : k ≤ 93)
    {C_col : LinearCode F (Fin 96)} (hmds : IsMDS C_col)
    (hfin : Module.finrank F C_col = k) (α : F) :
    ((96 - k) + 1) * max 4 (1 - 1) < k + (96 - k) ∧
      HasNodeFaultTolerance (gsrcArrayCode (m := 4) (a := 1) C_col α) (96 - k + 1) := by
  have hcond : ((96 - k) + 1) * max 4 (1 - 1) < k + (96 - k) := by
    simp only [Nat.sub_self, Nat.max_eq_left (Nat.zero_le 4)]
    omega
  have hcond6 : (96 - k + 1) * 4 < k + (96 - k) := by
    simp only [Nat.sub_self, Nat.max_eq_left (Nat.zero_le 4)] at hcond
    exact hcond
  exact ⟨hcond, theorem6 (n := 96) (by omega) (by omega) (by omega) hcond6 hmds hfin α⟩

/-- Concrete Table 3 Row 1 endpoint witness at `k = 81` (`(96, 81, 4, 1)`-GSRC, fault tolerance
`16`, repair locality `8`, average repair bandwidth ratio `5 / 81`). -/
theorem table3_row1_witness_k81 :
    ((96 - 81) + 1) * max 4 (1 - 1) < 81 + (96 - 81) ∧
      96 - 81 + 1 = 16 ∧
      min (2 * 4 + 1 - 1) (96 - 1) = 8 ∧
      gsrcAvgRepairBandwidthRatioRat 96 81 4 1 = 5 / 81 := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  rw [theorem10_avg_bandwidth_ratio_rat (by omega) (by omega) (by omega) (by omega)]
  norm_num

/-- Concrete Table 3 Row 1 endpoint witness at `k = 93` (`(96, 93, 4, 1)`-GSRC, fault tolerance
`4`, repair locality `8`, average repair bandwidth ratio `5 / 93`). -/
theorem table3_row1_witness_k93 :
    ((96 - 93) + 1) * max 4 (1 - 1) < 93 + (96 - 93) ∧
      96 - 93 + 1 = 4 ∧
      min (2 * 4 + 1 - 1) (96 - 1) = 8 ∧
      gsrcAvgRepairBandwidthRatioRat 96 93 4 1 = 5 / 93 := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  rw [theorem10_avg_bandwidth_ratio_rat (by omega) (by omega) (by omega) (by omega)]
  norm_num

/-- **Table 3 (`\label{tab:2.5}`, Row 2, `a = 2, n = 112, m = 7, k ∈ {100, ..., 107}`)**: for
every `k` with `100 ≤ k ≤ 107`, `(112, k, 7, 2)`-GSRC satisfies the Theorem 11 high-rate
threshold `((112 - k) + 2) * max 7 (2 - 1) < 112` (giving fault tolerance `114 - k`) and has
repair locality `15` and sub-packetization `9`. -/
theorem table3_row2_valid {k : ℕ} (hk_lo : 100 ≤ k) (hk_hi : k ≤ 107) :
    ((112 - k) + 2) * max 7 (2 - 1) < k + (112 - k) ∧
      min (2 * 7 + 2 - 1) (112 - 1) = 15 ∧
      7 + 2 = 9 := by
  refine ⟨?_, by decide, rfl⟩
  have hmax : max 7 (2 - 1) = 7 := by decide
  rw [hmax]
  omega

/-- Concrete Table 3 Row 2 endpoint witness at `k = 100` (`(112, 100, 7, 2)`-GSRC, fault tolerance
`14`, repair locality `15`, average repair bandwidth ratio `9 / 100`). -/
theorem table3_row2_witness_k100 :
    ((112 - 100) + 2) * max 7 (2 - 1) < 100 + (112 - 100) ∧
      112 - 100 + 2 = 14 ∧
      min (2 * 7 + 2 - 1) (112 - 1) = 15 ∧
      gsrcAvgRepairBandwidthRatioRat 112 100 7 2 = 9 / 100 := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  rw [theorem10_avg_bandwidth_ratio_rat (by omega) (by omega) (by omega) (by omega)]
  norm_num

/-- Concrete Table 3 Row 2 endpoint witness at `k = 107` (`(112, 107, 7, 2)`-GSRC, fault tolerance
`7`, repair locality `15`, average repair bandwidth ratio `9 / 107`). -/
theorem table3_row2_witness_k107 :
    ((112 - 107) + 2) * max 7 (2 - 1) < 107 + (112 - 107) ∧
      112 - 107 + 2 = 7 ∧
      min (2 * 7 + 2 - 1) (112 - 1) = 15 ∧
      gsrcAvgRepairBandwidthRatioRat 112 107 7 2 = 9 / 107 := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  rw [theorem10_avg_bandwidth_ratio_rat (by omega) (by omega) (by omega) (by omega)]
  norm_num

/-- **Table 3 (`\label{tab:2.5}`, Row 3, `a = 3, n = 300, m = 14, k ∈ {283, ..., 293}`)**: for
every `k` with `283 ≤ k ≤ 293`, `(300, k, 14, 3)`-GSRC satisfies the Theorem 11 high-rate
threshold `((300 - k) + 3) * max 14 (3 - 1) < 300` (giving fault tolerance `303 - k`) and has
repair locality `30` and sub-packetization `17`. -/
theorem table3_row3_valid {k : ℕ} (hk_lo : 283 ≤ k) (hk_hi : k ≤ 293) :
    ((300 - k) + 3) * max 14 (3 - 1) < k + (300 - k) ∧
      min (2 * 14 + 3 - 1) (300 - 1) = 30 ∧
      14 + 3 = 17 := by
  refine ⟨?_, by decide, rfl⟩
  have hmax : max 14 (3 - 1) = 14 := by decide
  rw [hmax]
  omega

/-- Concrete Table 3 Row 3 endpoint witness at `k = 283` (`(300, 283, 14, 3)`-GSRC, fault tolerance
`20`, repair locality `30`, average repair bandwidth ratio `17 / 283`). -/
theorem table3_row3_witness_k283 :
    ((300 - 283) + 3) * max 14 (3 - 1) < 283 + (300 - 283) ∧
      300 - 283 + 3 = 20 ∧
      min (2 * 14 + 3 - 1) (300 - 1) = 30 ∧
      gsrcAvgRepairBandwidthRatioRat 300 283 14 3 = 17 / 283 := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  rw [theorem10_avg_bandwidth_ratio_rat (by omega) (by omega) (by omega) (by omega)]
  norm_num

/-- Concrete Table 3 Row 3 endpoint witness at `k = 293` (`(300, 293, 14, 3)`-GSRC, fault tolerance
`10`, repair locality `30`, average repair bandwidth ratio `17 / 293`). -/
theorem table3_row3_witness_k293 :
    ((300 - 293) + 3) * max 14 (3 - 1) < 293 + (300 - 293) ∧
      300 - 293 + 3 = 10 ∧
      min (2 * 14 + 3 - 1) (300 - 1) = 30 ∧
      gsrcAvgRepairBandwidthRatioRat 300 293 14 3 = 17 / 293 := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  rw [theorem10_avg_bandwidth_ratio_rat (by omega) (by omega) (by omega) (by omega)]
  norm_num

end Table3Witnesses

end Papers.arxiv_2309_01963
