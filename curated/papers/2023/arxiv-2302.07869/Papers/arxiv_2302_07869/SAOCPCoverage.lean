module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadyot Bhatnagar, Huan Wang, Caiming Xiong,
   Yu Bai, "Improved Online Conformal Prediction via Strongly Adaptive Online Learning",
   arXiv:2302.07869 (v1), https://arxiv.org/abs/2302.07869. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07869.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Distribution-Free Coverage for Randomized SAOCP and SF-OGD Subsumption (`arXiv:2302.07869v1`)

Formalizes the distribution-free coverage theory for randomized expert aggregation (`sec:coverage`,
`proofs.tex:151-225`):

1. **Expected randomized miscoverage error (`eq:expected-err`)**:
   `expectedMiscoverage`, `expectedCoverageError`, and probability simplex lemmas for `saocpProb`.
2. **Distribution-free coverage bound (`thm:cbce_coverage_nonexp_full`, `thm:cbce_coverage_nonexp`,
   `eq:coverage_cbce`)**:
   For any nonnegative expert distribution sequence `p` summing to `1` over `[1..t]`, any bounded
   expert predictions `sExp i t ∈ [-η, D + η]` updated by normalized SF-OGD steps, and every
   `β ∈ (1 / 2, 1)`,
   `expectedCoverageError α S p sExp T ≤ ((D + 2 * η) / η) * T^(1/2 - β) + 2 * T^(β - 1) * S_β(T)`,
   together with the `⨅ β ∈ (1 / 2, 1)` form `thm_cbce_coverage_nonexp` and the instantiation
   `thm_cbce_coverage_nonexp_saocpProb` on `saocpProb`.
3. **Subsumption of SF-OGD (`appendix:subsume_discussion`)**:
   Setting `singleExpertProb t i := if i = 1 then 1 else 0`, proves
   `weightSmoothness_singleExpert_le` (`≤ 1 + (1 / (2 * (min α (1 - α))^2)) * (1 + log T)`) and
   its `α ≤ 1/2` specialization (`weightSmoothness_singleExpert_le_half`), recovering the
   `O((min α (1 - α))^(-2) * T^(-1/4) * (1 + log T))` rate at `β = 3/4`
   (`singleExpert_coverage_from_cbce`).

All declarations live strictly in `namespace Papers.arxiv_2302_07869`.
-/

namespace Papers.arxiv_2302_07869

@[expose] public section

open scoped BigOperators

/-! ### 1. Expected Randomized Miscoverage Error (`eq:expected-err`) -/

section ExpectedError

/-- Instantaneous expected miscoverage `∑_{i=1}^t p_{t,i} 1{ŝ_{t,i} < S_t}` (`eq:expected-err`). -/
noncomputable def expectedMiscoverage (_α : ℝ) (S : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (sExp : ℕ → ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, p t i * miscoverage (S t) (sExp i t)

theorem expectedMiscoverage_def (α : ℝ) (S : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (sExp : ℕ → ℕ → ℝ) (t : ℕ) :
    expectedMiscoverage α S p sExp t =
      ∑ i ∈ Finset.Icc 1 t, p t i * miscoverage (S t) (sExp i t) := rfl

/-- Time-averaged expected miscoverage error `|(1 / T) * ∑_{t=1}^T err_tilde_t - α|`. -/
noncomputable def expectedCoverageError (α : ℝ) (S : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (sExp : ℕ → ℕ → ℝ) (T : ℕ) : ℝ :=
  |((∑ t ∈ Finset.Icc 1 T, expectedMiscoverage α S p sExp t) / (T : ℝ)) - α|

theorem expectedCoverageError_def (α : ℝ) (S : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (sExp : ℕ → ℕ → ℝ) (T : ℕ) :
    expectedCoverageError α S p sExp T =
      |((∑ t ∈ Finset.Icc 1 T, expectedMiscoverage α S p sExp t) / (T : ℝ)) - α| := rfl

/-- When `∑_{i=1}^t p_{t,i} = 1`, `expectedMiscoverage` centered at `α` equals
`∑_{i=1}^t p_{t,i} * (-pinballGrad α (S t) (sExp i t))`. -/
theorem expectedMiscoverage_sub_eq {α : ℝ} {S : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {sExp : ℕ → ℕ → ℝ} {t : ℕ} (hp_sum : ∑ i ∈ Finset.Icc 1 t, p t i = 1) :
    expectedMiscoverage α S p sExp t - α =
      ∑ i ∈ Finset.Icc 1 t, p t i * (-pinballGrad α (S t) (sExp i t)) := by
  rw [expectedMiscoverage_def]
  calc ∑ i ∈ Finset.Icc 1 t, p t i * miscoverage (S t) (sExp i t) - α
      = ∑ i ∈ Finset.Icc 1 t, p t i * miscoverage (S t) (sExp i t) -
          (∑ i ∈ Finset.Icc 1 t, p t i) * α := by rw [hp_sum, one_mul]
    _ = ∑ i ∈ Finset.Icc 1 t, (p t i * miscoverage (S t) (sExp i t) - p t i * α) := by
        rw [Finset.sum_mul, Finset.sum_sub_distrib]
    _ = ∑ i ∈ Finset.Icc 1 t, p t i * (-pinballGrad α (S t) (sExp i t)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pinballGrad_def]
        ring

/-- For `t ≥ 1`, `expectedCoverageError` equals the normalized centered sum
`|∑_{t=1}^T (expectedMiscoverage α S p sExp t - α)| / T`. -/
theorem expectedCoverageError_eq_abs_sum_div {α : ℝ} {S : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {sExp : ℕ → ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) :
    expectedCoverageError α S p sExp T =
      |∑ t ∈ Finset.Icc 1 T, (expectedMiscoverage α S p sExp t - α)| / (T : ℝ) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  rw [expectedCoverageError_def, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  have hrew :
      (∑ t ∈ Finset.Icc 1 T, expectedMiscoverage α S p sExp t) / (T : ℝ) - α =
        (∑ t ∈ Finset.Icc 1 T, expectedMiscoverage α S p sExp t - (T : ℝ) * α) / (T : ℝ) := by
    field_simp [hT_pos.ne']
  rw [hrew, abs_div, abs_of_pos hT_pos]

/-- `saocpProb` vanishes outside `[1..t]`. -/
theorem saocpProb_eq_zero_of_not_mem_Icc (α D η lossScale : ℝ) (ktShift g : ℕ)
    (S : ℕ → ℝ) {t i : ℕ} (hi : i ∉ Finset.Icc 1 t) :
    saocpProb α D η lossScale ktShift g S t i = 0 := by
  refine saocpProb_eq_zero_of_notMem fun hact ↦ hi ?_
  have hm := mem_activeExperts_iff.mp hact
  exact Finset.mem_Icc.mpr ⟨hm.1, hm.2.1⟩

/-- For `g ≥ 1` and `t ≥ 1`, `saocpProb` sums to `1` over `Finset.Icc 1 t`. -/
theorem sum_saocpProb_Icc_eq_one (α D η lossScale : ℝ) {ktShift g : ℕ} (hg : 1 ≤ g)
    (S : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ i ∈ Finset.Icc 1 t, saocpProb α D η lossScale ktShift g S t i = 1 := by
  have hsub : activeExperts g t ⊆ Finset.Icc 1 t := by
    intro i hi
    have hm := mem_activeExperts_iff.mp hi
    exact Finset.mem_Icc.mpr ⟨hm.1, hm.2.1⟩
  have hsum : ∑ i ∈ activeExperts g t, saocpProb α D η lossScale ktShift g S t i =
      ∑ i ∈ Finset.Icc 1 t, saocpProb α D η lossScale ktShift g S t i := by
    refine Finset.sum_subset hsub fun i _ hi ↦ ?_
    exact saocpProb_eq_zero_of_notMem hi
  rw [← hsum]
  exact sum_saocpProb_active hg ht

end ExpectedError

/-! ### 2. Grouping Helpers and Distribution-Free Coverage (`thm:cbce_coverage_nonexp_full`) -/

section GroupingHelpers

private lemma groupEnd_eq (L T j : ℕ) : groupEnd L T j = min (j * L) T := rfl

private lemma expertGradNorm_eq (α : ℝ) (S : ℕ → ℝ) (sExp : ℕ → ℕ → ℝ) (i t : ℕ) :
    expertGradNorm α S sExp i t =
      Real.sqrt (∑ τ ∈ Finset.Icc i t, (pinballGrad α (S τ) (sExp i τ)) ^ 2) := rfl

private lemma groupWeightVariation_eq (α : ℝ) (S : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (sExp : ℕ → ℕ → ℝ) (L T j : ℕ) :
    groupWeightVariation α S p sExp L T j =
      let tPrev := groupEnd L T (j - 1)
      let tCurr := groupEnd L T j
      let G := Finset.Icc (tPrev + 1) tCurr
      if hG : G.Nonempty then
        Finset.sup' G hG fun t ↦
          ∑ i ∈ Finset.Icc 1 t,
            |p t i - (if i ≤ tPrev then p tPrev i *
              (expertGradNorm α S sExp i tPrev / expertGradNorm α S sExp i t) else 0)|
      else 0 := rfl

private lemma weightSmoothness_eq (α : ℝ) (S : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (sExp : ℕ → ℕ → ℝ) (T : ℕ) (β : ℝ) :
    weightSmoothness α S p sExp T β =
      let L := Nat.ceil ((T : ℝ) ^ β)
      let K := Nat.ceil ((T : ℝ) / (L : ℝ))
      1 + ∑ j ∈ Finset.Icc 2 K, groupWeightVariation α S p sExp L T j := rfl

private lemma expertGradNorm_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : ℕ → ℝ)
    (sExp : ℕ → ℕ → ℝ) {i t : ℕ} (hit : i ≤ t) :
    0 < expertGradNorm α S sExp i t := by
  rw [expertGradNorm_eq, Real.sqrt_pos]
  have hc_pos : 0 < min α (1 - α) := lt_min hα0 (sub_pos.mpr hα1)
  have hc_le : min α (1 - α) ≤ |pinballGrad α (S t) (sExp i t)| :=
    min_le_abs_pinballGrad hα0.le hα1.le (S t) (sExp i t)
  have hsq_pos : 0 < (pinballGrad α (S t) (sExp i t)) ^ 2 := by
    rw [← sq_abs (pinballGrad α (S t) (sExp i t))]
    exact lt_of_lt_of_le (sq_pos_of_pos hc_pos) (pow_le_pow_left₀ hc_pos.le hc_le 2)
  have hle : (pinballGrad α (S t) (sExp i t)) ^ 2 ≤
      ∑ τ ∈ Finset.Icc i t, (pinballGrad α (S τ) (sExp i τ)) ^ 2 :=
    Finset.single_le_sum (f := fun τ ↦ (pinballGrad α (S τ) (sExp i τ)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_Icc.mpr ⟨hit, le_rfl⟩)
  exact lt_of_lt_of_le hsq_pos hle

private lemma expertGradNorm_le_sqrt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : ℕ → ℝ)
    (sExp : ℕ → ℕ → ℝ) {i t T : ℕ} (_hi1 : 1 ≤ i) (hit : i ≤ t) (htT : t ≤ T) :
    expertGradNorm α S sExp i t ≤ Real.sqrt (T : ℝ) := by
  rw [expertGradNorm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ τ ∈ Finset.Icc i t, (pinballGrad α (S τ) (sExp i τ)) ^ 2
      ≤ ∑ _τ ∈ Finset.Icc i t, (1 : ℝ) := by
        refine Finset.sum_le_sum fun τ _ ↦ ?_
        rw [← sq_abs (pinballGrad α (S τ) (sExp i τ))]
        have hle1 : |pinballGrad α (S τ) (sExp i τ)| ≤ 1 :=
          abs_pinballGrad_le_one hα0.le hα1.le _ _
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hle1 2
    _ = ((Finset.Icc i t).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (T : ℝ) := by
        rw [Nat.card_Icc]
        exact_mod_cast (by omega : t + 1 - i ≤ T)

private lemma sum_sub_succ_eq_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Icc (a + 1) b, (f (t + 1) - f t) = f (b + 1) - f (a + 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hEmpty : Finset.Icc (a + 1) a = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hEmpty, Finset.sum_empty, sub_self]
  | succ k hk ih =>
    have hsplit : Finset.Icc (a + 1) (k + 1) = insert (k + 1) (Finset.Icc (a + 1) k) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    ring

private lemma groupEnd_mono (L T : ℕ) : Monotone (groupEnd L T) := by
  intro j₁ j₂ hj
  simp only [groupEnd_eq]
  exact min_le_min_right T (Nat.mul_le_mul_right L hj)

private lemma sum_Icc_partition_groupEnd {L T K : ℕ} (hK : 1 ≤ K) (hTK : T ≤ K * L)
    (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 T, f t =
      ∑ j ∈ Finset.Icc 1 K,
        ∑ t ∈ Finset.Icc (groupEnd L T (j - 1) + 1) (groupEnd L T j), f t := by
  have hdisj : ∀ j₁ ∈ Finset.Icc 1 K, ∀ j₂ ∈ Finset.Icc 1 K, j₁ ≠ j₂ →
      Disjoint (Finset.Icc (groupEnd L T (j₁ - 1) + 1) (groupEnd L T j₁))
        (Finset.Icc (groupEnd L T (j₂ - 1) + 1) (groupEnd L T j₂)) := by
    intro j₁ _ j₂ _ hne
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy
    simp only [Finset.mem_Icc] at hx hy
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm : groupEnd L T j₁ ≤ groupEnd L T (j₂ - 1) := groupEnd_mono L T (by omega)
      omega
    · have hm : groupEnd L T j₂ ≤ groupEnd L T (j₁ - 1) := groupEnd_mono L T (by omega)
      omega
  have hunion : (Finset.Icc 1 K).biUnion
      (fun j ↦ Finset.Icc (groupEnd L T (j - 1) + 1) (groupEnd L T j)) = Finset.Icc 1 T := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨j, _, ht1, ht2⟩
      have h0 : groupEnd L T 0 ≤ groupEnd L T (j - 1) := groupEnd_mono L T (Nat.zero_le _)
      have h0eq : groupEnd L T 0 = 0 := by simp [groupEnd_eq]
      have hKT : groupEnd L T j ≤ T := by simp [groupEnd_eq]
      omega
    · intro ⟨ht1, htT⟩
      let Sidx := (Finset.Icc 1 K).filter (fun j ↦ t ≤ groupEnd L T j)
      have hKmem : K ∈ Sidx := by
        simp only [Sidx, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hK, le_rfl⟩, ?_⟩
        rw [groupEnd_eq]
        exact le_min (le_trans htT hTK) htT
      have hSne : Sidx.Nonempty := ⟨K, hKmem⟩
      let j := Sidx.min' hSne
      have hjmem := Finset.mem_filter.mp (Finset.min'_mem Sidx hSne)
      have hj_icc := Finset.mem_Icc.mp hjmem.1
      have hj_lo : groupEnd L T (j - 1) < t := by
        by_cases hj1 : j = 1
        · rw [hj1]; simp only [Nat.sub_self, groupEnd_eq, zero_mul, Nat.zero_min]; exact ht1
        · by_contra hle
          have hnot : t ≤ groupEnd L T (j - 1) := not_lt.mp hle
          have hmem_prev : j - 1 ∈ Sidx := by
            simp only [Sidx, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by omega, by omega⟩, hnot⟩
          have hmin := Finset.min'_le Sidx (j - 1) hmem_prev
          omega
      exact ⟨j, hj_icc, by omega, hjmem.2⟩
  rw [← hunion, Finset.sum_biUnion hdisj]

private lemma grouping_params {T : ℕ} {β : ℝ} (hT : 1 ≤ T) (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    let L := Nat.ceil ((T : ℝ) ^ β)
    let K := Nat.ceil ((T : ℝ) / (L : ℝ))
    1 ≤ L ∧ (T : ℝ) ^ β ≤ (L : ℝ) ∧ (L : ℝ) ≤ 2 * (T : ℝ) ^ β ∧
      1 ≤ K ∧ T ≤ K * L ∧ (K - 1) * L < T ∧
        ((K - 1 : ℕ) : ℝ) ≤ (T : ℝ) ^ (1 - β) ∧ K ≤ T := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hβ0 : 0 < β := by linarith [hβ.1]
  set L := Nat.ceil ((T : ℝ) ^ β)
  set K := Nat.ceil ((T : ℝ) / (L : ℝ))
  have hTβ_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ β := Real.one_le_rpow hT_ge1 hβ0.le
  have hL_pos : 1 ≤ L := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hT_pos β)
  have hL_ge : (T : ℝ) ^ β ≤ (L : ℝ) := Nat.le_ceil _
  have hL_lt : (L : ℝ) < (T : ℝ) ^ β + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL_le2 : (L : ℝ) ≤ 2 * (T : ℝ) ^ β := by linarith
  have hL_real_pos : (0 : ℝ) < L := by exact_mod_cast hL_pos
  have hK_pos : 1 ≤ K := Nat.ceil_pos.mpr (div_pos hT_pos hL_real_pos)
  have hTK_real : (T : ℝ) ≤ (K : ℝ) * (L : ℝ) := (div_le_iff₀ hL_real_pos).mp (Nat.le_ceil _)
  have hTK : T ≤ K * L := by exact_mod_cast hTK_real
  have hK_lt : (K : ℝ) < (T : ℝ) / (L : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hKm1_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hK_pos
  have hKm1_lt : ((K - 1 : ℕ) : ℝ) < (T : ℝ) / (L : ℝ) := by linarith
  have hKm1L_lt : ((K - 1) * L : ℕ) < T := by
    have h1 : ((K - 1 : ℕ) : ℝ) * (L : ℝ) < (T : ℝ) := (lt_div_iff₀ hL_real_pos).mp hKm1_lt
    exact_mod_cast h1
  have hTL_le : (T : ℝ) / (L : ℝ) ≤ (T : ℝ) ^ (1 - β) := by
    rw [div_le_iff₀ hL_real_pos]
    calc (T : ℝ)
        = (T : ℝ) ^ (1 - β) * (T : ℝ) ^ β := by
          rw [← Real.rpow_add hT_pos, show (1 - β) + β = (1 : ℝ) by ring, Real.rpow_one]
      _ ≤ (T : ℝ) ^ (1 - β) * (L : ℝ) :=
          mul_le_mul_of_nonneg_left hL_ge (Real.rpow_nonneg hT_pos.le _)
  have hK_le_T : K ≤ T := by
    refine Nat.ceil_le.mpr ?_
    exact div_le_self hT_pos.le (by exact_mod_cast hL_pos)
  exact ⟨hL_pos, hL_ge, hL_le2, hK_pos, hTK, hKm1L_lt, hKm1_lt.le.trans hTL_le, hK_le_T⟩

private lemma group_card_le {L T j : ℕ} (hLT : (j - 1) * L ≤ T) :
    ((Finset.Icc (groupEnd L T (j - 1) + 1) (groupEnd L T j)).card : ℝ) ≤ (L : ℝ) := by
  have hprev : groupEnd L T (j - 1) = (j - 1) * L := by
    rw [groupEnd_eq, min_eq_left hLT]
  have hcurr : groupEnd L T j ≤ j * L := by
    rw [groupEnd_eq]
    exact min_le_left _ _
  rw [Nat.card_Icc, hprev]
  have hdiff : j * L - (j - 1) * L ≤ L := by
    rcases j with _ | k
    · simp
    · rw [Nat.succ_sub_one, Nat.succ_mul]
      omega
  exact_mod_cast (by omega : groupEnd L T j + 1 - ((j - 1) * L + 1) ≤ L)

end GroupingHelpers

/-! ### 3. Distribution-Free Coverage (`thm:cbce_coverage_nonexp_full`) -/

section CoverageBounds

private lemma cbce_group_ge2_bound {α D η : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) {S : ℕ → ℝ} {p : ℕ → ℕ → ℝ} {sExp : ℕ → ℕ → ℝ} {T L K j : ℕ}
    (hL : 1 ≤ L) (hKm1L : (K - 1) * L < T) (hj : j ∈ Finset.Icc 2 K)
    (hp_nn : ∀ t i, 0 ≤ p t i)
    (hp_sum : ∀ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Icc 1 t, p t i = 1)
    (hsExp_mem : ∀ i t, 1 ≤ i → i ≤ t → t ≤ T + 1 → sExp i t ∈ Set.Icc (-η) (D + η))
    (hsExp_step : ∀ i t, 1 ≤ i → i ≤ t → t ≤ T →
      sExp i (t + 1) - sExp i t =
        if expertGradNorm α S sExp i t = 0 then 0
        else -η * pinballGrad α (S t) (sExp i t) / expertGradNorm α S sExp i t) :
    |∑ t ∈ Finset.Icc (groupEnd L T (j - 1) + 1) (groupEnd L T j),
        (expectedMiscoverage α S p sExp t - α)| ≤
      ((D + 2 * η) / η) * Real.sqrt (T : ℝ) +
        (L : ℝ) * groupWeightVariation α S p sExp L T j := by
  have hj_mem := Finset.mem_Icc.mp hj
  have hj2 : 2 ≤ j := hj_mem.1
  have hjK : j ≤ K := hj_mem.2
  set tPrev := groupEnd L T (j - 1)
  set tCurr := groupEnd L T j
  have htPrev_lt_T : (j - 1) * L < T :=
    lt_of_le_of_lt (Nat.mul_le_mul_right L (by omega)) hKm1L
  have htPrev_eq : tPrev = (j - 1) * L := by
    simp only [tPrev, groupEnd_eq]
    exact min_eq_left htPrev_lt_T.le
  have htPrev_pos : 1 ≤ tPrev := by
    rw [htPrev_eq]
    exact Nat.mul_pos (by omega) hL
  have htPrev_le_T : tPrev ≤ T := htPrev_eq ▸ htPrev_lt_T.le
  have htCurr_le_T : tCurr ≤ T := by simp only [tCurr, groupEnd_eq]; exact min_le_right _ _
  have htPrev_lt_tCurr : tPrev < tCurr := by
    simp only [tCurr, groupEnd_eq]
    have h1 : tPrev + 1 ≤ T := htPrev_eq ▸ htPrev_lt_T
    have h2 : tPrev + 1 ≤ j * L := by
      rw [htPrev_eq]
      have hsplit : j * L = (j - 1) * L + L := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    have hmin : tPrev + 1 ≤ min (j * L) T := le_min h2 h1
    omega
  let G := Finset.Icc (tPrev + 1) tCurr
  have hterm_eq : ∀ t ∈ G,
      expectedMiscoverage α S p sExp t - α =
        (1 / η) * (∑ i ∈ Finset.Icc 1 tPrev,
          p tPrev i * expertGradNorm α S sExp i tPrev * (sExp i (t + 1) - sExp i t)) +
        (1 / η) * (∑ i ∈ Finset.Icc 1 t,
          (p t i - (if i ≤ tPrev then p tPrev i *
            (expertGradNorm α S sExp i tPrev / expertGradNorm α S sExp i t) else 0)) *
            (expertGradNorm α S sExp i t * (sExp i (t + 1) - sExp i t))) := by
    intro t ht
    have ht_mem := Finset.mem_Icc.mp ht
    have ht1 : 1 ≤ t := by omega
    have htT : t ≤ T := by omega
    rw [expectedMiscoverage_sub_eq (hp_sum t (Finset.mem_Icc.mpr ⟨ht1, htT⟩))]
    have hstep_id : ∀ i ∈ Finset.Icc 1 t,
        -pinballGrad α (S t) (sExp i t) =
          (1 / η) * (expertGradNorm α S sExp i t * (sExp i (t + 1) - sExp i t)) := by
      intro i hi
      have hi_mem := Finset.mem_Icc.mp hi
      have hgn_pos := expertGradNorm_pos hα0 hα1 S sExp hi_mem.2
      have hst := hsExp_step i t hi_mem.1 hi_mem.2 htT
      rw [ite_eq_right hgn_pos.ne'] at hst
      rw [hst]
      field_simp [hη.ne', hgn_pos.ne']
    have hsum1 : ∑ i ∈ Finset.Icc 1 t, p t i * (-pinballGrad α (S t) (sExp i t)) =
        (1 / η) * ∑ i ∈ Finset.Icc 1 t,
          p t i * expertGradNorm α S sExp i t * (sExp i (t + 1) - sExp i t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hstep_id i hi]
      ring
    have hsum_prev :
        ∑ i ∈ Finset.Icc 1 t,
          (if i ≤ tPrev then p tPrev i * expertGradNorm α S sExp i tPrev else 0) *
            (sExp i (t + 1) - sExp i t) =
          ∑ i ∈ Finset.Icc 1 tPrev,
            p tPrev i * expertGradNorm α S sExp i tPrev * (sExp i (t + 1) - sExp i t) := by
      have hflt : (Finset.Icc 1 t).filter (· ≤ tPrev) = Finset.Icc 1 tPrev := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      calc ∑ i ∈ Finset.Icc 1 t,
            (if i ≤ tPrev then p tPrev i * expertGradNorm α S sExp i tPrev else 0) *
              (sExp i (t + 1) - sExp i t)
          = ∑ i ∈ Finset.Icc 1 t,
              (if i ≤ tPrev then p tPrev i * expertGradNorm α S sExp i tPrev *
                (sExp i (t + 1) - sExp i t) else 0) := by
              refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        _ = ∑ i ∈ (Finset.Icc 1 t).filter (· ≤ tPrev),
              p tPrev i * expertGradNorm α S sExp i tPrev * (sExp i (t + 1) - sExp i t) := by
              rw [Finset.sum_filter]
        _ = ∑ i ∈ Finset.Icc 1 tPrev,
              p tPrev i * expertGradNorm α S sExp i tPrev * (sExp i (t + 1) - sExp i t) := by
              rw [hflt]
    have hsplit_inner :
        ∑ i ∈ Finset.Icc 1 t,
          p t i * expertGradNorm α S sExp i t * (sExp i (t + 1) - sExp i t) =
          (∑ i ∈ Finset.Icc 1 tPrev,
            p tPrev i * expertGradNorm α S sExp i tPrev * (sExp i (t + 1) - sExp i t)) +
          ∑ i ∈ Finset.Icc 1 t,
            (p t i - (if i ≤ tPrev then p tPrev i *
              (expertGradNorm α S sExp i tPrev / expertGradNorm α S sExp i t) else 0)) *
              (expertGradNorm α S sExp i t * (sExp i (t + 1) - sExp i t)) := by
      rw [← hsum_prev, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_mem := Finset.mem_Icc.mp hi
      have hgn_pos := expertGradNorm_pos hα0 hα1 S sExp hi_mem.2
      by_cases hip : i ≤ tPrev
      · simp only [hip, ↓reduceIte]
        field_simp [hgn_pos.ne']
        ring
      · simp only [hip, ↓reduceIte]
        ring
    rw [hsum1, hsplit_inner, mul_add]
  have hsum_G :
      ∑ t ∈ G, (expectedMiscoverage α S p sExp t - α) =
        (1 / η) * (∑ i ∈ Finset.Icc 1 tPrev,
          p tPrev i * expertGradNorm α S sExp i tPrev *
            (sExp i (tCurr + 1) - sExp i (tPrev + 1))) +
        (1 / η) * (∑ t ∈ G, ∑ i ∈ Finset.Icc 1 t,
          (p t i - (if i ≤ tPrev then p tPrev i *
            (expertGradNorm α S sExp i tPrev / expertGradNorm α S sExp i t) else 0)) *
            (expertGradNorm α S sExp i t * (sExp i (t + 1) - sExp i t))) := by
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, sum_sub_succ_eq_telescope (sExp i) htPrev_lt_tCurr.le]
  have hpart1 :
      |(1 / η) * (∑ i ∈ Finset.Icc 1 tPrev,
        p tPrev i * expertGradNorm α S sExp i tPrev *
          (sExp i (tCurr + 1) - sExp i (tPrev + 1)))| ≤
        ((D + 2 * η) / η) * Real.sqrt (T : ℝ) := by
    have hsum_p_prev : ∑ i ∈ Finset.Icc 1 tPrev, p tPrev i = 1 :=
      hp_sum tPrev (Finset.mem_Icc.mpr ⟨htPrev_pos, htPrev_le_T⟩)
    calc |(1 / η) * (∑ i ∈ Finset.Icc 1 tPrev,
            p tPrev i * expertGradNorm α S sExp i tPrev *
              (sExp i (tCurr + 1) - sExp i (tPrev + 1)))|
        = (1 / η) * |∑ i ∈ Finset.Icc 1 tPrev,
            p tPrev i * expertGradNorm α S sExp i tPrev *
              (sExp i (tCurr + 1) - sExp i (tPrev + 1))| := by
            rw [abs_mul, abs_of_pos (div_pos one_pos hη)]
      _ ≤ (1 / η) * ∑ i ∈ Finset.Icc 1 tPrev,
            |p tPrev i * expertGradNorm α S sExp i tPrev *
              (sExp i (tCurr + 1) - sExp i (tPrev + 1))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / η) * ∑ i ∈ Finset.Icc 1 tPrev,
            p tPrev i * (Real.sqrt (T : ℝ) * (D + 2 * η)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
            have hi_mem := Finset.mem_Icc.mp hi
            have hp_i := hp_nn tPrev i
            have hgn_nn : 0 ≤ expertGradNorm α S sExp i tPrev := by
              rw [expertGradNorm_eq]; exact Real.sqrt_nonneg _
            have hgn_le : expertGradNorm α S sExp i tPrev ≤ Real.sqrt (T : ℝ) :=
              expertGradNorm_le_sqrt hα0 hα1 S sExp hi_mem.1 hi_mem.2 htPrev_le_T
            have hmem1 := hsExp_mem i (tCurr + 1) hi_mem.1 (by omega) (by omega)
            have hmem2 := hsExp_mem i (tPrev + 1) hi_mem.1 (by omega) (by omega)
            have hdiff_le : |sExp i (tCurr + 1) - sExp i (tPrev + 1)| ≤ D + 2 * η := by
              rw [abs_sub_le_iff]
              constructor <;> linarith [hmem1.1, hmem1.2, hmem2.1, hmem2.2]
            rw [abs_mul, abs_mul, abs_of_nonneg hp_i, abs_of_nonneg hgn_nn, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hp_i
            exact mul_le_mul hgn_le hdiff_le (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = ((D + 2 * η) / η) * Real.sqrt (T : ℝ) := by
            rw [← Finset.sum_mul, hsum_p_prev, one_mul]
            ring
  have hpart2 :
      |(1 / η) * (∑ t ∈ G, ∑ i ∈ Finset.Icc 1 t,
        (p t i - (if i ≤ tPrev then p tPrev i *
          (expertGradNorm α S sExp i tPrev / expertGradNorm α S sExp i t) else 0)) *
          (expertGradNorm α S sExp i t * (sExp i (t + 1) - sExp i t)))| ≤
        (L : ℝ) * groupWeightVariation α S p sExp L T j := by
    have hinner_t : ∀ t ∈ G,
        ∑ i ∈ Finset.Icc 1 t,
          |(p t i - (if i ≤ tPrev then p tPrev i *
            (expertGradNorm α S sExp i tPrev / expertGradNorm α S sExp i t) else 0)) *
            ((1 / η) * (expertGradNorm α S sExp i t * (sExp i (t + 1) - sExp i t)))| ≤
          groupWeightVariation α S p sExp L T j := by
      intro t ht
      have ht_mem := Finset.mem_Icc.mp ht
      have htT : t ≤ T := by omega
      calc ∑ i ∈ Finset.Icc 1 t,
            |(p t i - (if i ≤ tPrev then p tPrev i *
              (expertGradNorm α S sExp i tPrev / expertGradNorm α S sExp i t) else 0)) *
              ((1 / η) * (expertGradNorm α S sExp i t * (sExp i (t + 1) - sExp i t)))|
          ≤ ∑ i ∈ Finset.Icc 1 t,
              |p t i - (if i ≤ tPrev then p tPrev i *
                (expertGradNorm α S sExp i tPrev / expertGradNorm α S sExp i t) else 0)| := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi_mem := Finset.mem_Icc.mp hi
              have hgn_pos := expertGradNorm_pos hα0 hα1 S sExp hi_mem.2
              have hst := hsExp_step i t hi_mem.1 hi_mem.2 htT
              rw [ite_eq_right hgn_pos.ne'] at hst
              have hfac : (1 / η) * (expertGradNorm α S sExp i t * (sExp i (t + 1) - sExp i t)) =
                  -pinballGrad α (S t) (sExp i t) := by
                rw [hst]; field_simp [hη.ne', hgn_pos.ne']
              rw [abs_mul, hfac, abs_neg]
              exact mul_le_of_le_one_right (abs_nonneg _)
                (abs_pinballGrad_le_one hα0.le hα1.le _ _)
        _ ≤ groupWeightVariation α S p sExp L T j := le_groupWeightVariation ht
    calc |(1 / η) * (∑ t ∈ G, ∑ i ∈ Finset.Icc 1 t,
            (p t i - (if i ≤ tPrev then p tPrev i *
              (expertGradNorm α S sExp i tPrev / expertGradNorm α S sExp i t) else 0)) *
              (expertGradNorm α S sExp i t * (sExp i (t + 1) - sExp i t)))|
        = |∑ t ∈ G, ∑ i ∈ Finset.Icc 1 t,
            (p t i - (if i ≤ tPrev then p tPrev i *
              (expertGradNorm α S sExp i tPrev / expertGradNorm α S sExp i t) else 0)) *
              ((1 / η) * (expertGradNorm α S sExp i t * (sExp i (t + 1) - sExp i t)))| := by
            rw [Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ t ∈ G, ∑ i ∈ Finset.Icc 1 t,
            |(p t i - (if i ≤ tPrev then p tPrev i *
              (expertGradNorm α S sExp i tPrev / expertGradNorm α S sExp i t) else 0)) *
              ((1 / η) * (expertGradNorm α S sExp i t * (sExp i (t + 1) - sExp i t)))| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦
              Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _t ∈ G, groupWeightVariation α S p sExp L T j := Finset.sum_le_sum hinner_t
      _ = (G.card : ℝ) * groupWeightVariation α S p sExp L T j := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * groupWeightVariation α S p sExp L T j := by
            refine mul_le_mul_of_nonneg_right (group_card_le htPrev_lt_T.le)
              (groupWeightVariation_nonneg α S p sExp L T j)
  rw [hsum_G]
  exact (abs_add_le _ _).trans (add_le_add hpart1 hpart2)

/-- **Theorem (`thm:cbce_coverage_nonexp_full`, `proofs.tex:151-202`)**:
Generic distribution-free coverage bound for randomized expert aggregation.
For any nonnegative expert probability sequence `p` summing to `1` over `[1..t]`, any bounded
normalized SF-OGD expert trajectories `sExp i t ∈ [-η, D + η]`, and any `β ∈ (1 / 2, 1)`,
`expectedCoverageError α S p sExp T ≤ ((D + 2 * η) / η) * T^(1/2 - β) + 2 * T^(β - 1) * S_β(T)`. -/
theorem thm_cbce_coverage_nonexp_full {α D η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 ≤ D)
    (hη : 0 < η) {S : ℕ → ℝ} {p : ℕ → ℕ → ℝ} {sExp : ℕ → ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hp_nn : ∀ t i, 0 ≤ p t i)
    (hp_sum : ∀ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Icc 1 t, p t i = 1)
    (hsExp_mem : ∀ i t, 1 ≤ i → i ≤ t → t ≤ T + 1 → sExp i t ∈ Set.Icc (-η) (D + η))
    (hsExp_step : ∀ i t, 1 ≤ i → i ≤ t → t ≤ T →
      sExp i (t + 1) - sExp i t =
        if expertGradNorm α S sExp i t = 0 then 0
        else -η * pinballGrad α (S t) (sExp i t) / expertGradNorm α S sExp i t)
    {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    expectedCoverageError α S p sExp T ≤
      ((D + 2 * η) / η) * (T : ℝ) ^ (1 / 2 - β) +
        2 * (T : ℝ) ^ (β - 1) * weightSmoothness α S p sExp T β := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨hL_pos, _, hL_le2, hK_pos, hTK, hKm1L, hKm1_le, _⟩ := grouping_params hT hβ
  set L := Nat.ceil ((T : ℝ) ^ β)
  set K := Nat.ceil ((T : ℝ) / (L : ℝ))
  have hG1 :
      |∑ t ∈ Finset.Icc (groupEnd L T 0 + 1) (groupEnd L T 1),
        (expectedMiscoverage α S p sExp t - α)| ≤ (L : ℝ) := by
    have hG1_sub : Finset.Icc (groupEnd L T 0 + 1) (groupEnd L T 1) ⊆ Finset.Icc 1 T := by
      intro t ht
      simp only [Finset.mem_Icc, groupEnd_eq] at ht ⊢
      exact ⟨by omega, ht.2.trans (min_le_right _ _)⟩
    calc |∑ t ∈ Finset.Icc (groupEnd L T 0 + 1) (groupEnd L T 1),
            (expectedMiscoverage α S p sExp t - α)|
        ≤ ∑ t ∈ Finset.Icc (groupEnd L T 0 + 1) (groupEnd L T 1),
            |expectedMiscoverage α S p sExp t - α| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.Icc (groupEnd L T 0 + 1) (groupEnd L T 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have ht_icc := hG1_sub ht
          rw [expectedMiscoverage_sub_eq (hp_sum t ht_icc)]
          calc |∑ i ∈ Finset.Icc 1 t, p t i * (-pinballGrad α (S t) (sExp i t))|
              ≤ ∑ i ∈ Finset.Icc 1 t, |p t i * (-pinballGrad α (S t) (sExp i t))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ Finset.Icc 1 t, p t i := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [abs_mul, abs_neg, abs_of_nonneg (hp_nn t i)]
                exact mul_le_of_le_one_right (hp_nn t i)
                  (abs_pinballGrad_le_one hα0.le hα1.le _ _)
            _ = 1 := hp_sum t ht_icc
      _ = ((Finset.Icc (groupEnd L T 0 + 1) (groupEnd L T 1)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (L : ℝ) := group_card_le (j := 1) (by simp)
  have hpart :
      ∑ t ∈ Finset.Icc 1 T, (expectedMiscoverage α S p sExp t - α) =
        (∑ t ∈ Finset.Icc (groupEnd L T 0 + 1) (groupEnd L T 1),
          (expectedMiscoverage α S p sExp t - α)) +
        ∑ j ∈ Finset.Icc 2 K,
          ∑ t ∈ Finset.Icc (groupEnd L T (j - 1) + 1) (groupEnd L T j),
            (expectedMiscoverage α S p sExp t - α) := by
    have hIcc_split : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [sum_Icc_partition_groupEnd hK_pos hTK (fun t ↦ expectedMiscoverage α S p sExp t - α),
      hIcc_split, Finset.sum_insert (by simp)]
  have hSβ_ge1 : 1 ≤ weightSmoothness α S p sExp T β :=
    one_le_weightSmoothness α S p sExp T β
  have hC_nn : 0 ≤ (D + 2 * η) / η := by positivity
  have hsum_abs :
      |∑ t ∈ Finset.Icc 1 T, (expectedMiscoverage α S p sExp t - α)| ≤
        ((D + 2 * η) / η) * (T : ℝ) ^ (3 / 2 - β) +
          2 * (T : ℝ) ^ β * weightSmoothness α S p sExp T β := by
    have hsplit_ge2 :
        ∑ j ∈ Finset.Icc 2 K,
          (((D + 2 * η) / η) * Real.sqrt (T : ℝ) +
            (L : ℝ) * groupWeightVariation α S p sExp L T j) =
          ((K - 1 : ℕ) : ℝ) * (((D + 2 * η) / η) * Real.sqrt (T : ℝ)) +
            (L : ℝ) * ∑ j ∈ Finset.Icc 2 K, groupWeightVariation α S p sExp L T j := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ← Finset.mul_sum]
      have hcard : K + 1 - 2 = K - 1 := by omega
      rw [hcard]
    have hws_eq :
        (L : ℝ) + (L : ℝ) * ∑ j ∈ Finset.Icc 2 K, groupWeightVariation α S p sExp L T j =
          (L : ℝ) * weightSmoothness α S p sExp T β := by
      rw [weightSmoothness_eq]
      dsimp only
      ring
    have hterm1 :
        ((K - 1 : ℕ) : ℝ) * (((D + 2 * η) / η) * Real.sqrt (T : ℝ)) ≤
          ((D + 2 * η) / η) * (T : ℝ) ^ (3 / 2 - β) := by
      calc ((K - 1 : ℕ) : ℝ) * (((D + 2 * η) / η) * Real.sqrt (T : ℝ))
          ≤ (T : ℝ) ^ (1 - β) * (((D + 2 * η) / η) * Real.sqrt (T : ℝ)) :=
            mul_le_mul_of_nonneg_right hKm1_le (mul_nonneg hC_nn (Real.sqrt_nonneg _))
        _ = ((D + 2 * η) / η) * ((T : ℝ) ^ (1 - β) * (T : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow]; ring
        _ = ((D + 2 * η) / η) * (T : ℝ) ^ (3 / 2 - β) := by
            rw [← Real.rpow_add hT_pos, show (1 - β) + (1 / 2 : ℝ) = 3 / 2 - β by ring]
    have hterm2 :
        (L : ℝ) * weightSmoothness α S p sExp T β ≤
          2 * (T : ℝ) ^ β * weightSmoothness α S p sExp T β :=
      mul_le_mul_of_nonneg_right hL_le2 (by linarith [hSβ_ge1])
    calc |∑ t ∈ Finset.Icc 1 T, (expectedMiscoverage α S p sExp t - α)|
        ≤ |∑ t ∈ Finset.Icc (groupEnd L T 0 + 1) (groupEnd L T 1),
            (expectedMiscoverage α S p sExp t - α)| +
          ∑ j ∈ Finset.Icc 2 K,
            |∑ t ∈ Finset.Icc (groupEnd L T (j - 1) + 1) (groupEnd L T j),
              (expectedMiscoverage α S p sExp t - α)| := by
            rw [hpart]
            exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ (L : ℝ) + ∑ j ∈ Finset.Icc 2 K,
            (((D + 2 * η) / η) * Real.sqrt (T : ℝ) +
              (L : ℝ) * groupWeightVariation α S p sExp L T j) := by
            refine add_le_add hG1 (Finset.sum_le_sum fun j hj ↦ ?_)
            exact cbce_group_ge2_bound hα0 hα1 hη hL_pos hKm1L hj hp_nn hp_sum
              hsExp_mem hsExp_step
      _ = ((K - 1 : ℕ) : ℝ) * (((D + 2 * η) / η) * Real.sqrt (T : ℝ)) +
            (L : ℝ) * weightSmoothness α S p sExp T β := by
            rw [hsplit_ge2, ← hws_eq]
            ring
      _ ≤ ((D + 2 * η) / η) * (T : ℝ) ^ (3 / 2 - β) +
            2 * (T : ℝ) ^ β * weightSmoothness α S p sExp T β := add_le_add hterm1 hterm2
  rw [expectedCoverageError_eq_abs_sum_div hT]
  calc |∑ t ∈ Finset.Icc 1 T, (expectedMiscoverage α S p sExp t - α)| / (T : ℝ)
      ≤ (((D + 2 * η) / η) * (T : ℝ) ^ (3 / 2 - β) +
          2 * (T : ℝ) ^ β * weightSmoothness α S p sExp T β) / (T : ℝ) :=
          div_le_div_of_nonneg_right hsum_abs hT_pos.le
    _ = ((D + 2 * η) / η) * ((T : ℝ) ^ (3 / 2 - β) / (T : ℝ)) +
          2 * ((T : ℝ) ^ β / (T : ℝ)) * weightSmoothness α S p sExp T β := by ring
    _ = ((D + 2 * η) / η) * (T : ℝ) ^ (1 / 2 - β) +
          2 * (T : ℝ) ^ (β - 1) * weightSmoothness α S p sExp T β := by
          rw [← Real.rpow_sub_one hT_pos.ne', ← Real.rpow_sub_one hT_pos.ne']
          rw [show (3 / 2 - β) - 1 = 1 / 2 - β by ring]

/-- **Theorem (`thm:cbce_coverage_nonexp`, `eq:coverage_cbce`, `theory.tex:66-73`,
`proofs.tex:160`)**: Infimum form over `β ∈ (1 / 2, 1)` on the subtype `Set.Ioo (1 / 2 : ℝ) 1`. -/
theorem thm_cbce_coverage_nonexp {α D η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 ≤ D)
    (hη : 0 < η) {S : ℕ → ℝ} {p : ℕ → ℕ → ℝ} {sExp : ℕ → ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hp_nn : ∀ t i, 0 ≤ p t i)
    (hp_sum : ∀ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Icc 1 t, p t i = 1)
    (hsExp_mem : ∀ i t, 1 ≤ i → i ≤ t → t ≤ T + 1 → sExp i t ∈ Set.Icc (-η) (D + η))
    (hsExp_step : ∀ i t, 1 ≤ i → i ≤ t → t ≤ T →
      sExp i (t + 1) - sExp i t =
        if expertGradNorm α S sExp i t = 0 then 0
        else -η * pinballGrad α (S t) (sExp i t) / expertGradNorm α S sExp i t) :
    expectedCoverageError α S p sExp T ≤
      max ((D + 2 * η) / η) 2 *
        ⨅ β : Set.Ioo (1 / 2 : ℝ) 1,
          ((T : ℝ) ^ (1 / 2 - (β : ℝ)) +
            (T : ℝ) ^ ((β : ℝ) - 1) * weightSmoothness α S p sExp T (β : ℝ)) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  let C := max ((D + 2 * η) / η) 2
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have : Nonempty (Set.Ioo (1 / 2 : ℝ) 1) := ⟨⟨3 / 4, by norm_num, by norm_num⟩⟩
  have hle_every : ∀ β : Set.Ioo (1 / 2 : ℝ) 1,
      expectedCoverageError α S p sExp T / C ≤
        (T : ℝ) ^ (1 / 2 - (β : ℝ)) +
          (T : ℝ) ^ ((β : ℝ) - 1) * weightSmoothness α S p sExp T (β : ℝ) := by
    intro β
    rw [div_le_iff₀ hC_pos, mul_comm]
    have hfull := thm_cbce_coverage_nonexp_full hα0 hα1 hD hη hT hp_nn hp_sum hsExp_mem
      hsExp_step β.2
    have hws_nn : 0 ≤ weightSmoothness α S p sExp T (β : ℝ) :=
      le_trans zero_le_one (one_le_weightSmoothness α S p sExp T (β : ℝ))
    have h1 : ((D + 2 * η) / η) * (T : ℝ) ^ (1 / 2 - (β : ℝ)) ≤
        C * (T : ℝ) ^ (1 / 2 - (β : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT_pos.le _)
    have h2 : 2 * (T : ℝ) ^ ((β : ℝ) - 1) * weightSmoothness α S p sExp T (β : ℝ) ≤
        C * ((T : ℝ) ^ ((β : ℝ) - 1) * weightSmoothness α S p sExp T (β : ℝ)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (Real.rpow_nonneg hT_pos.le _) hws_nn)
    linarith
  have hinf := le_ciInf hle_every
  rwa [div_le_iff₀ hC_pos, mul_comm] at hinf

/-- Instantiation of `thm_cbce_coverage_nonexp_full` on SAOCP aggregation weights `saocpProb`
from `Defs.lean`. -/
theorem thm_cbce_coverage_nonexp_saocpProb {α D η lossScale : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hD : 0 ≤ D) (hη : 0 < η) {ktShift g : ℕ} (hg : 1 ≤ g) {S : ℕ → ℝ} {sExp : ℕ → ℕ → ℝ}
    {T : ℕ} (hT : 1 ≤ T)
    (hsExp_mem : ∀ i t, 1 ≤ i → i ≤ t → t ≤ T + 1 → sExp i t ∈ Set.Icc (-η) (D + η))
    (hsExp_step : ∀ i t, 1 ≤ i → i ≤ t → t ≤ T →
      sExp i (t + 1) - sExp i t =
        if expertGradNorm α S sExp i t = 0 then 0
        else -η * pinballGrad α (S t) (sExp i t) / expertGradNorm α S sExp i t)
    {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    expectedCoverageError α S (saocpProb α D η lossScale ktShift g S) sExp T ≤
      ((D + 2 * η) / η) * (T : ℝ) ^ (1 / 2 - β) +
        2 * (T : ℝ) ^ (β - 1) *
          weightSmoothness α S (saocpProb α D η lossScale ktShift g S) sExp T β :=
  thm_cbce_coverage_nonexp_full hα0 hα1 hD hη hT
    (saocpProb_nonneg α D η lossScale ktShift g S)
    (fun _t ht ↦ sum_saocpProb_Icc_eq_one α D η lossScale hg S (Finset.mem_Icc.mp ht).1)
    hsExp_mem hsExp_step hβ

end CoverageBounds

/-! ### 4. Subsumption of SF-OGD (`appendix:subsume_discussion`, `proofs.tex:204-225`) -/

section Subsumption

/-- Single-expert aggregation weights `p_{t, 1} = 1` and `p_{t, i} = 0` for `i ≠ 1`
(`appendix:subsume_discussion`). -/
def singleExpertProb (_t i : ℕ) : ℝ :=
  if i = 1 then 1 else 0

@[simp]
theorem singleExpertProb_one (t : ℕ) : singleExpertProb t 1 = 1 := by
  simp [singleExpertProb]

@[simp]
theorem singleExpertProb_of_ne {t i : ℕ} (hi : i ≠ 1) : singleExpertProb t i = 0 := by
  simp [singleExpertProb, hi]

theorem singleExpertProb_nonneg (t i : ℕ) : 0 ≤ singleExpertProb t i := by
  by_cases hi : i = 1 <;> simp [hi]

theorem sum_singleExpertProb_eq_one {t : ℕ} (ht : 1 ≤ t) :
    ∑ i ∈ Finset.Icc 1 t, singleExpertProb t i = 1 := by
  rw [Finset.sum_eq_single 1]
  · simp
  · intro i _ hi; simp [hi]
  · intro h1; exact False.elim (h1 (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩))

/-- Under `singleExpertProb`, `expectedMiscoverage` reduces to expert `1`'s miscoverage. -/
theorem expectedMiscoverage_singleExpert (α : ℝ) (S : ℕ → ℝ) (sExp : ℕ → ℕ → ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    expectedMiscoverage α S singleExpertProb sExp t = miscoverage (S t) (sExp 1 t) := by
  rw [expectedMiscoverage_def, Finset.sum_eq_single 1]
  · simp
  · intro i _ hi; simp [hi]
  · intro h1; exact False.elim (h1 (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩))

private lemma empiricalCoverageError_eq (α : ℝ) (S sHat : ℕ → ℝ) (T : ℕ) :
    empiricalCoverageError α S sHat T =
      |((∑ t ∈ Finset.Icc 1 T, miscoverage (S t) (sHat t)) / (T : ℝ)) - α| := rfl

/-- Under `singleExpertProb`, `expectedCoverageError` reduces to `empiricalCoverageError`
of expert `1`. -/
theorem expectedCoverageError_singleExpert (α : ℝ) (S : ℕ → ℝ) (sExp : ℕ → ℕ → ℝ)
    (T : ℕ) :
    expectedCoverageError α S singleExpertProb sExp T =
      empiricalCoverageError α S (sExp 1) T := by
  rw [expectedCoverageError_def, empiricalCoverageError_eq]
  have hsum : ∑ t ∈ Finset.Icc 1 T, expectedMiscoverage α S singleExpertProb sExp t =
      ∑ t ∈ Finset.Icc 1 T, miscoverage (S t) (sExp 1 t) :=
    Finset.sum_congr rfl fun t ht ↦
      expectedMiscoverage_singleExpert α S sExp (Finset.mem_Icc.mp ht).1
  rw [hsum]

private lemma sum_inv_Icc_le_one_add_log : ∀ n : ℕ, 1 ≤ n →
    ∑ m ∈ Finset.Icc 1 n, (1 / (m : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk1_pos.ne']; ring
      linarith
    push_cast at hstep ⊢
    linarith

private lemma one_sub_sqrt_div_sqrt_add_le {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    1 - Real.sqrt x / Real.sqrt (x + y) ≤ y / (2 * x) := by
  have hsxy_pos : 0 < Real.sqrt (x + y) := Real.sqrt_pos.mpr (by linarith)
  have hdiff_mul :
      (Real.sqrt (x + y) - Real.sqrt x) * (Real.sqrt (x + y) + Real.sqrt x) = y := by
    nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt (by linarith : 0 ≤ x + y)]
  have hden_le : 2 * x ≤ Real.sqrt (x + y) * (Real.sqrt (x + y) + Real.sqrt x) := by
    have h1 : x ≤ Real.sqrt (x + y) * Real.sqrt x := by
      calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx.le).symm
        _ ≤ Real.sqrt (x + y) * Real.sqrt x :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    have h2 : x ≤ Real.sqrt (x + y) * Real.sqrt (x + y) := by
      calc x ≤ x + y := by linarith
        _ = Real.sqrt (x + y) * Real.sqrt (x + y) := (Real.mul_self_sqrt (by linarith)).symm
    linarith
  have heq : 1 - Real.sqrt x / Real.sqrt (x + y) =
      y / (Real.sqrt (x + y) * (Real.sqrt (x + y) + Real.sqrt x)) := by
    have hsum_ne : Real.sqrt (x + y) + Real.sqrt x ≠ 0 := by positivity
    calc 1 - Real.sqrt x / Real.sqrt (x + y)
        = (Real.sqrt (x + y) - Real.sqrt x) / Real.sqrt (x + y) := by
          field_simp [hsxy_pos.ne']
      _ = ((Real.sqrt (x + y) - Real.sqrt x) * (Real.sqrt (x + y) + Real.sqrt x)) /
            (Real.sqrt (x + y) * (Real.sqrt (x + y) + Real.sqrt x)) := by
          field_simp [hsxy_pos.ne', hsum_ne]
      _ = y / (Real.sqrt (x + y) * (Real.sqrt (x + y) + Real.sqrt x)) := by
          rw [hdiff_mul]
  rw [heq]
  exact div_le_div_of_nonneg_left hy (by positivity) hden_le

/-- **Subsumption bound (`appendix:subsume_discussion`, `proofs.tex:209-225`)**:
For single-expert aggregation `singleExpertProb`, any `α ∈ (0, 1)`, `T ≥ 1`, and `β ∈ (1 / 2, 1)`,
`weightSmoothness α S singleExpertProb sExp T β ≤`
`1 + (1 / (2 * (min α (1 - α)) ^ 2)) * (1 + log T)`. -/
theorem weightSmoothness_singleExpert_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : ℕ → ℝ) (sExp : ℕ → ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T)
    {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    weightSmoothness α S singleExpertProb sExp T β ≤
      1 + (1 / (2 * (min α (1 - α)) ^ 2)) * (1 + Real.log (T : ℝ)) := by
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  set c := min α (1 - α)
  have hc_pos : 0 < c := lt_min hα0 (sub_pos.mpr hα1)
  obtain ⟨hL_pos, _, _, _, _, hKm1L, _, _⟩ := grouping_params hT hβ
  set L := Nat.ceil ((T : ℝ) ^ β)
  set K := Nat.ceil ((T : ℝ) / (L : ℝ))
  rw [weightSmoothness_eq]
  dsimp only
  by_cases hK1 : K ≤ 1
  · have hEmpty : Finset.Icc 2 K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hEmpty, Finset.sum_empty, add_zero]
    have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT_ge1
    have hterm_nn : 0 ≤ (1 / (2 * c ^ 2)) * (1 + Real.log (T : ℝ)) := by positivity
    linarith
  have hK2 : 2 ≤ K := Nat.lt_of_not_ge hK1
  have hgroup_le : ∀ j ∈ Finset.Icc 2 K,
      groupWeightVariation α S singleExpertProb sExp L T j ≤
        1 / (2 * c ^ 2 * ((j - 1 : ℕ) : ℝ)) := by
    intro j hj
    have hj_mem := Finset.mem_Icc.mp hj
    have hj2 : 2 ≤ j := hj_mem.1
    have hjK : j ≤ K := hj_mem.2
    set tPrev := groupEnd L T (j - 1)
    set tCurr := groupEnd L T j
    have htPrev_lt_T : (j - 1) * L < T :=
      lt_of_le_of_lt (Nat.mul_le_mul_right L (by omega)) hKm1L
    have htPrev_eq : tPrev = (j - 1) * L := by
      simp only [tPrev, groupEnd_eq]
      exact min_eq_left htPrev_lt_T.le
    have htPrev_pos : 1 ≤ tPrev := htPrev_eq ▸ Nat.mul_pos (by omega) hL_pos
    have htCurr_le : tCurr ≤ j * L := by simp only [tCurr, groupEnd_eq]; exact min_le_left _ _
    rw [groupWeightVariation_eq]
    dsimp only
    split_ifs with hG
    · refine Finset.sup'_le hG _ fun t ht ↦ ?_
      have ht_mem := Finset.mem_Icc.mp ht
      have ht_gt : tPrev < t := ht_mem.1
      have ht_le_jL : t ≤ j * L := ht_mem.2.trans htCurr_le
      have hsum_single :
          ∑ i ∈ Finset.Icc 1 t,
            |singleExpertProb t i - (if i ≤ tPrev then singleExpertProb tPrev i *
              (expertGradNorm α S sExp i tPrev / expertGradNorm α S sExp i t) else 0)| =
            |1 - expertGradNorm α S sExp 1 tPrev / expertGradNorm α S sExp 1 t| := by
        rw [Finset.sum_eq_single 1]
        · simp [htPrev_pos]
        · intro i _ hi
          simp [hi]
        · intro h1
          exact False.elim (h1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
      rw [hsum_single]
      set x := ∑ τ ∈ Finset.Icc 1 tPrev, (pinballGrad α (S τ) (sExp 1 τ)) ^ 2
      set y := ∑ τ ∈ Finset.Icc (tPrev + 1) t, (pinballGrad α (S τ) (sExp 1 τ)) ^ 2
      have hy_nn : 0 ≤ y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hx_ge : c ^ 2 * (tPrev : ℝ) ≤ x := by
        calc c ^ 2 * (tPrev : ℝ)
            = ∑ _τ ∈ Finset.Icc 1 tPrev, c ^ 2 := by
              simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
                mul_comm]
          _ ≤ x := by
              refine Finset.sum_le_sum fun τ _ ↦ ?_
              rw [← sq_abs (pinballGrad α (S τ) (sExp 1 τ))]
              exact pow_le_pow_left₀ hc_pos.le (min_le_abs_pinballGrad hα0.le hα1.le _ _) 2
      have hx_pos : 0 < x := by
        have hpos : 0 < c ^ 2 * (tPrev : ℝ) := by positivity
        linarith
      have hy_le : y ≤ (L : ℝ) := by
        calc y ≤ ∑ _τ ∈ Finset.Icc (tPrev + 1) t, (1 : ℝ) := by
              refine Finset.sum_le_sum fun τ _ ↦ ?_
              rw [← sq_abs (pinballGrad α (S τ) (sExp 1 τ))]
              simpa only [one_pow] using
                pow_le_pow_left₀ (abs_nonneg _) (abs_pinballGrad_le_one hα0.le hα1.le _ _) 2
          _ = ((Finset.Icc (tPrev + 1) t).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (L : ℝ) := by
              rw [Nat.card_Icc, htPrev_eq]
              have hjL : j * L = (j - 1) * L + L := by rw [← Nat.succ_mul]; congr 1; omega
              exact_mod_cast (by omega : t + 1 - ((j - 1) * L + 1) ≤ L)
      have hsplit_xy : ∑ τ ∈ Finset.Icc 1 t, (pinballGrad α (S τ) (sExp 1 τ)) ^ 2 = x + y := by
        have hunion : Finset.Icc 1 t = Finset.Icc 1 tPrev ∪ Finset.Icc (tPrev + 1) t := by
          ext τ; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        rw [hunion, Finset.sum_union]
        rw [Finset.disjoint_iff_ne]
        intro a ha b hb
        simp only [Finset.mem_Icc] at ha hb
        omega
      have hgn1 : expertGradNorm α S sExp 1 tPrev = Real.sqrt x := by
        rw [expertGradNorm_eq]
      have hgn2 : expertGradNorm α S sExp 1 t = Real.sqrt (x + y) := by
        rw [expertGradNorm_eq, hsplit_xy]
      rw [hgn1, hgn2]
      have hratio_le1 : Real.sqrt x / Real.sqrt (x + y) ≤ 1 :=
        (div_le_one (Real.sqrt_pos.mpr (by linarith))).mpr (Real.sqrt_le_sqrt (by linarith))
      rw [abs_of_nonneg (sub_nonneg.mpr hratio_le1)]
      calc 1 - Real.sqrt x / Real.sqrt (x + y)
          ≤ y / (2 * x) := one_sub_sqrt_div_sqrt_add_le hx_pos hy_nn
        _ ≤ (L : ℝ) / (2 * (c ^ 2 * (tPrev : ℝ))) :=
            div_le_div₀ (by positivity) hy_le (by positivity) (by nlinarith)
        _ = 1 / (2 * c ^ 2 * ((j - 1 : ℕ) : ℝ)) := by
            rw [htPrev_eq, Nat.cast_mul]
            have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
            have hL_real_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
            field_simp [hc_pos.ne', hj1_pos.ne', hL_real_pos.ne']
    · positivity
  have hreind : ∑ j ∈ Finset.Icc 2 K, (1 / (2 * c ^ 2 * ((j - 1 : ℕ) : ℝ))) =
      (1 / (2 * c ^ 2)) * ∑ m ∈ Finset.Icc 1 (K - 1), (1 / (m : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; exact ⟨m + 1, ⟨by omega, by omega⟩, by omega⟩
    · intro j _; ring
  have hlog_K : 1 + Real.log (((K - 1 : ℕ) : ℝ)) ≤ 1 + Real.log (T : ℝ) := by
    have hKm1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K - 1)
    have hKm1_le_T : ((K - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : K - 1 ≤ T)
    linarith [Real.log_le_log hKm1_pos hKm1_le_T]
  calc 1 + ∑ j ∈ Finset.Icc 2 K, groupWeightVariation α S singleExpertProb sExp L T j
      ≤ 1 + ∑ j ∈ Finset.Icc 2 K, (1 / (2 * c ^ 2 * ((j - 1 : ℕ) : ℝ))) :=
        add_le_add le_rfl (Finset.sum_le_sum hgroup_le)
    _ = 1 + (1 / (2 * c ^ 2)) * ∑ m ∈ Finset.Icc 1 (K - 1), (1 / (m : ℝ)) := by rw [hreind]
    _ ≤ 1 + (1 / (2 * c ^ 2)) * (1 + Real.log (((K - 1 : ℕ) : ℝ))) := by
        gcongr
        exact sum_inv_Icc_le_one_add_log (K - 1) (by omega)
    _ ≤ 1 + (1 / (2 * c ^ 2)) * (1 + Real.log (T : ℝ)) := by gcongr

/-- Specialization of `weightSmoothness_singleExpert_le` for `α ≤ 1 / 2`, where
`min α (1 - α) = α` (`proofs.tex:223`). -/
theorem weightSmoothness_singleExpert_le_half {α : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2)
    (S : ℕ → ℝ) (sExp : ℕ → ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T)
    {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    weightSmoothness α S singleExpertProb sExp T β ≤
      1 + (1 / (2 * α ^ 2)) * (1 + Real.log (T : ℝ)) := by
  have hmin : min α (1 - α) = α := min_eq_left (by linarith)
  simpa [hmin] using weightSmoothness_singleExpert_le hα0 (by linarith) S sExp hT hβ

/-- **Corollary (`appendix:subsume_discussion`, `proofs.tex:209-225`)**:
Choosing `β = 3 / 4` in `thm_cbce_coverage_nonexp_full` with `singleExpertProb` recovers
`O((min α (1 - α))^(-2) * T^(-1/4) * (1 + log T))` coverage error for single-expert SF-OGD. -/
theorem singleExpert_coverage_from_cbce {α D η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 ≤ D)
    (hη : 0 < η) {S : ℕ → ℝ} {sExp : ℕ → ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hsExp_mem : ∀ i t, 1 ≤ i → i ≤ t → t ≤ T + 1 → sExp i t ∈ Set.Icc (-η) (D + η))
    (hsExp_step : ∀ i t, 1 ≤ i → i ≤ t → t ≤ T →
      sExp i (t + 1) - sExp i t =
        if expertGradNorm α S sExp i t = 0 then 0
        else -η * pinballGrad α (S t) (sExp i t) / expertGradNorm α S sExp i t) :
    empiricalCoverageError α S (sExp 1) T ≤
      ((D + 4 * η) / η + (min α (1 - α))⁻¹ ^ 2 * (1 + Real.log (T : ℝ))) *
        (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hβ : (3 / 4 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcbce := thm_cbce_coverage_nonexp_full hα0 hα1 hD hη hT singleExpertProb_nonneg
    (fun _ ht ↦ sum_singleExpertProb_eq_one (Finset.mem_Icc.mp ht).1)
    hsExp_mem hsExp_step hβ
  have hws := weightSmoothness_singleExpert_le hα0 hα1 S sExp hT hβ
  have h12 : (1 / 2 : ℝ) - (3 / 4 : ℝ) = -(1 / 4 : ℝ) := by norm_num
  have h34 : (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) := by norm_num
  rw [expectedCoverageError_singleExpert] at hcbce
  rw [h12, h34] at hcbce
  have hws_scaled :
      2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) *
          weightSmoothness α S singleExpertProb sExp T (3 / 4 : ℝ) ≤
        2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) *
          (1 + (1 / (2 * (min α (1 - α)) ^ 2)) * (1 + Real.log (T : ℝ))) :=
    mul_le_mul_of_nonneg_left hws (by positivity)
  have halg :
      ((D + 2 * η) / η) * (T : ℝ) ^ (-(1 / 4 : ℝ)) +
          2 * (T : ℝ) ^ (-(1 / 4 : ℝ)) *
            (1 + (1 / (2 * (min α (1 - α)) ^ 2)) * (1 + Real.log (T : ℝ))) =
        ((D + 4 * η) / η + (min α (1 - α))⁻¹ ^ 2 * (1 + Real.log (T : ℝ))) *
          (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hc_pos : 0 < min α (1 - α) := lt_min hα0 (sub_pos.mpr hα1)
    rw [inv_pow]
    field_simp [hη.ne', hc_pos.ne']
    ring
  exact hcbce.trans ((add_le_add le_rfl hws_scaled).trans_eq halg)

/-- Specialization of `singleExpert_coverage_from_cbce` for `α ≤ 1 / 2`, recovering the
`O(α^(-2) * T^(-1/4) * (1 + log T))` bound (`appendix:subsume_discussion`). -/
theorem singleExpert_coverage_from_cbce_half {α D η : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2)
    (hD : 0 ≤ D) (hη : 0 < η) {S : ℕ → ℝ} {sExp : ℕ → ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hsExp_mem : ∀ i t, 1 ≤ i → i ≤ t → t ≤ T + 1 → sExp i t ∈ Set.Icc (-η) (D + η))
    (hsExp_step : ∀ i t, 1 ≤ i → i ≤ t → t ≤ T →
      sExp i (t + 1) - sExp i t =
        if expertGradNorm α S sExp i t = 0 then 0
        else -η * pinballGrad α (S t) (sExp i t) / expertGradNorm α S sExp i t) :
    empiricalCoverageError α S (sExp 1) T ≤
      ((D + 4 * η) / η + α⁻¹ ^ 2 * (1 + Real.log (T : ℝ))) *
        (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hmin : min α (1 - α) = α := min_eq_left (by linarith)
  simpa [hmin] using
    singleExpert_coverage_from_cbce hα0 (by linarith) hD hη hT hsExp_mem hsExp_step

end Subsumption

end

end Papers.arxiv_2302_07869
