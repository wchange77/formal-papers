module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban, "Risk-Controlled Post-Processing of
Decision Policies", arXiv:2605.06479 (v1), https://arxiv.org/abs/2605.06479. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2605_06479.RankDefs
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Low-Sum Block Bounds and Interior Crossing Probabilities

This module proves the suffix low-sum block expectation bound (`cor:low-sum-b`) and the interior
crossing / right-endpoint exclusion lemma (`lem:Eint-all-high-prob`) for Sunay Joshi, Tao Wang,
Hamed Hassani, and Edgar Dobriban, *"Risk-Controlled Post-Processing of Decision Policies"*
(`arXiv:2605.06479v1`), under standard Lean axioms.

## Main declarations

- `liftFinSeq`, `lowSumThresh`, `integral_lowSumBlockLength_le_fin`,
  `integral_lowSumBlockLength_le`, `cor_low_sum_b`: suffix low-sum block bounds (`cor:low-sum-b`).
- `looBaselineRate`, `interiorEvent`, `allInteriorEvent`, `interiorRankThresh`,
  `prob_compl_allInteriorEvent_le`, `augRank_lt_of_interior`, `looRank_lt_of_interior`,
  `lem_Eint_all_high_prob`, `lem_Eint_all_high_prob_eventually`: interior crossing and
  explicit-$N$ rank exclusion (`lem:Eint-all-high-prob`).

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2605.06479v1`):
Appendix C.5–C.6 and Appendix D.11–D.12 (`cor:low-sum-b`, `lem:Eint-all-high-prob`).
-/

@[expose] public section

namespace Papers.arxiv_2605_06479

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open scoped ENNReal NNReal Topology

section LowSumBlockBounds

/-- Embed a `Fin N`-indexed sequence into `1`-indexed `ℕ → ℝ`, padding outside `{1, ..., N}`
with `0`. -/
def liftFinSeq {N : ℕ} (S : Fin N → ℝ) (t : ℕ) : ℝ :=
  if h : 1 ≤ t ∧ t ≤ N then S ⟨t - 1, by omega⟩ else 0

theorem liftFinSeq_def {N : ℕ} (S : Fin N → ℝ) (t : ℕ) :
    liftFinSeq S t = if h : 1 ≤ t ∧ t ≤ N then S ⟨t - 1, by omega⟩ else 0 :=
  rfl

@[simp]
theorem liftFinSeq_succ {N : ℕ} (S : Fin N → ℝ) (k : Fin N) :
    liftFinSeq S ((k : ℕ) + 1) = S k := by
  have hk : 1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ N := ⟨Nat.succ_pos _, k.isLt⟩
  rw [liftFinSeq_def]; split_ifs; congr 1

theorem lowSumBlockLength_congr {S₁ S₂ : ℕ → ℝ} {i₀ n : ℕ} (b : ℝ)
    (hcongr : ∀ t, i₀ ≤ t → t ≤ n → S₁ t = S₂ t) :
    lowSumBlockLength S₁ i₀ n b = lowSumBlockLength S₂ i₀ n b := by
  classical
  simp only [lowSumBlockLength_def]; congr 2; ext h
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_right fun ⟨_, _⟩ ↦ exists_congr fun r ↦
    and_congr_right fun hir ↦ and_congr_right fun hrn ↦ ?_
  rw [Finset.sum_congr rfl fun t ht ↦
    hcongr t (hir.trans (Finset.mem_Icc.mp ht).1) ((Finset.mem_Icc.mp ht).2.trans hrn)]

/-- Explicit sample-size threshold $N_0(\lambda) = \max\bigl(2,
\lceil (1 - \exp(-\lambda^2 / 8))^{-2} \rceil\bigr)$ (independent of $b$) ensuring that the
tail sum in the suffix low-sum block bound is at most $1$. -/
def lowSumThresh (lam : ℝ) : ℕ :=
  max 2 (Nat.ceil ((1 - Real.exp (-lam ^ 2 / 8))⁻¹ ^ 2))

theorem lowSumThresh_def (lam : ℝ) :
    lowSumThresh lam = max 2 (Nat.ceil ((1 - Real.exp (-lam ^ 2 / 8))⁻¹ ^ 2)) := rfl

theorem two_le_lowSumThresh (lam : ℝ) : 2 ≤ lowSumThresh lam := le_max_left _ _

theorem lowSumThresh_spec {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : lowSumThresh lam ≤ n) :
    2 ≤ n ∧ 1 / ((n : ℝ) * (1 - Real.exp (-lam ^ 2 / 8)) ^ 2) ≤ 1 := by
  have h2 : 2 ≤ n := (two_le_lowSumThresh lam).trans hn
  have hceil : Nat.ceil ((1 - Real.exp (-lam ^ 2 / 8))⁻¹ ^ 2) ≤ n := (le_max_right 2 _).trans hn
  have hpos8 : 0 < lam ^ 2 / 8 := by positivity
  have h1mr : 0 < 1 - Real.exp (-lam ^ 2 / 8) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hle_n : (1 - Real.exp (-lam ^ 2 / 8))⁻¹ ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
  have hpos_n : (0 : ℝ) < n := by positivity
  refine ⟨h2, ?_⟩
  rw [one_div, inv_le_one₀ (by positivity)]
  rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)] at hle_n
  nlinarith

private theorem le_lowSumBlockLength_iff (S : ℕ → ℝ) (i₀ n : ℕ) (b : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    m ≤ lowSumBlockLength S i₀ n b ↔
      ∃ h ∈ Finset.Icc m n, ∃ r ∈ Finset.Icc i₀ (n + 1 - h),
        (∑ t ∈ Finset.Icc r (r + h - 1), S t) ≤ b := by
  classical
  let A := insert 0 (@Finset.filter ℕ (fun h ↦ ∃ r : ℕ, i₀ ≤ r ∧ r + h - 1 ≤ n ∧
      (∑ t ∈ Finset.Icc r (r + h - 1), S t) ≤ b) (Classical.decPred _) (Finset.Icc 1 n))
  have hne : A.Nonempty := Finset.insert_nonempty 0 _
  change m ≤ A.max' hne ↔ _
  constructor
  · intro hle
    rcases Finset.mem_insert.mp (Finset.max'_mem A hne) with h0 | hfilt
    · omega
    · rcases Finset.mem_filter.mp hfilt with ⟨hIcc, r, hir, hrn, hsum⟩
      exact ⟨A.max' hne, Finset.mem_Icc.mpr ⟨hle, (Finset.mem_Icc.mp hIcc).2⟩, r,
        Finset.mem_Icc.mpr ⟨hir, by omega⟩, hsum⟩
  · rintro ⟨h, hh, r, hr, hsum⟩
    rcases Finset.mem_Icc.mp hh with ⟨hmh, hhn⟩
    rcases Finset.mem_Icc.mp hr with ⟨hir, _⟩
    exact hmh.trans (le_lowSumBlockLength_of_block S (hm.trans hmh) hhn hir (by omega) hsum)

/-- Measurability of `lowSumBlockLength` evaluated on a `Fin N`-indexed sequence of measurable
random variables. -/
theorem measurable_lowSumBlockLength_fin {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : Fin N → Ω → ℝ) (hmeas : ∀ k, Measurable (S k)) (i₀ : ℕ) (b : ℝ) :
    Measurable (fun ω ↦ lowSumBlockLength (liftFinSeq (fun k ↦ S k ω)) i₀ N b) := by
  have hlift_meas : ∀ t, Measurable (fun ω ↦ liftFinSeq (fun k ↦ S k ω) t) := fun t ↦ by
    by_cases ht : 1 ≤ t ∧ t ≤ N
    · convert hmeas ⟨t - 1, by omega⟩ using 1; ext ω; rw [liftFinSeq_def]; split_ifs; rfl
    · convert measurable_const (a := (0 : ℝ)) using 1; ext ω; rw [liftFinSeq_def]; split_ifs; rfl
  have hle_meas : ∀ m : ℕ, MeasurableSet
      {ω | m ≤ lowSumBlockLength (liftFinSeq (fun k ↦ S k ω)) i₀ N b} := fun m ↦ by
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have heq : {ω | m ≤ lowSumBlockLength (liftFinSeq (fun k ↦ S k ω)) i₀ N b} =
          ⋃ h ∈ Finset.Icc m N, ⋃ r ∈ Finset.Icc i₀ (N + 1 - h),
            {ω | (∑ t ∈ Finset.Icc r (r + h - 1), liftFinSeq (fun k ↦ S k ω) t) ≤ b} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        exact le_lowSumBlockLength_iff _ i₀ N b (Nat.pos_of_ne_zero hm0)
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun h _ ↦ Finset.measurableSet_biUnion _ fun r _ ↦
        measurableSet_le (Finset.measurable_sum _ fun t _ ↦ hlift_meas t) measurable_const
  intro s _
  have hpre : (fun ω ↦ lowSumBlockLength (liftFinSeq (fun k ↦ S k ω)) i₀ N b) ⁻¹' s =
      ⋃ k ∈ s, {ω | k ≤ lowSumBlockLength (liftFinSeq (fun k ↦ S k ω)) i₀ N b} \
        {ω | k + 1 ≤ lowSumBlockLength (liftFinSeq (fun k ↦ S k ω)) i₀ N b} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_sdiff, Set.mem_ofPred_eq,
      exists_prop]
    exact ⟨fun hm ↦ ⟨_, hm, le_rfl, Nat.not_succ_le_self _⟩,
      fun ⟨k, hk, h1, h2⟩ ↦ by rwa [show lowSumBlockLength _ i₀ N b = k by omega]⟩
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ (hle_meas k).diff (hle_meas (k + 1))

/-- Measurability of `lowSumBlockLength` evaluated on a `ℕ`-indexed sequence of measurable
random variables. -/
theorem measurable_lowSumBlockLength {Ω : Type*} [MeasurableSpace Ω]
    (S : ℕ → Ω → ℝ) (hmeas : ∀ t, Measurable (S t)) {i₀ : ℕ} (hi₀ : 1 ≤ i₀) (n : ℕ) (b : ℝ) :
    Measurable (fun ω ↦ lowSumBlockLength (fun t ↦ S t ω) i₀ n b) := by
  let Sfin : Fin n → Ω → ℝ := fun k ω ↦ S ((k : ℕ) + 1) ω
  convert measurable_lowSumBlockLength_fin Sfin (fun k ↦ hmeas ((k : ℕ) + 1)) i₀ b using 1
  ext ω; refine lowSumBlockLength_congr b fun t ht1 htn ↦ ?_
  have hmem : 1 ≤ t ∧ t ≤ n := ⟨hi₀.trans ht1, htn⟩
  rw [liftFinSeq_def]; split_ifs; simp only [Sfin]; congr 1; omega

private theorem sum_liftFinSeq_Icc_eq_finset {N : ℕ} (S : Fin N → ℝ) {r m : ℕ}
    (hr1 : 1 ≤ r) (hrm : r + m - 1 ≤ N) :
    (∑ t ∈ Finset.Icc r (r + m - 1), liftFinSeq S t) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ r ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ r + m - 1),
        S k := by
  refine Finset.sum_bij (fun t ht ↦ ⟨t - 1, by
      rcases Finset.mem_Icc.mp ht with ⟨_, _⟩; omega⟩) ?_ ?_ ?_ ?_
  · intro t ht; rcases Finset.mem_Icc.mp ht with ⟨_, _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro t₁ ht₁ t₂ ht₂ heq; rcases Finset.mem_Icc.mp ht₁ with ⟨ht1, _⟩
    rcases Finset.mem_Icc.mp ht₂ with ⟨ht2, _⟩
    have := congrArg Fin.val heq; dsimp only at this; omega
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨(k : ℕ) + 1, Finset.mem_Icc.mpr hk, Fin.ext (by simp)⟩
  · intro t ht; rcases Finset.mem_Icc.mp ht with ⟨hrt, htr⟩
    have hmem : 1 ≤ t ∧ t ≤ N := ⟨hr1.trans hrt, htr.trans hrm⟩
    rw [liftFinSeq_def]; split_ifs; rfl

/-- Hoeffding tail bound for a single contiguous block sum in a `Fin N`-indexed independent
sequence bounded in `[-1, 1]`. -/
theorem prob_blockSum_le_exp_fin {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} (S : Fin N → Ω → ℝ)
    (hindep : iIndepFun S P) (hmeas : ∀ k, Measurable (S k))
    (hbdd : ∀ k, ∀ᵐ ω ∂P, S k ω ∈ Set.Icc (-1 : ℝ) 1)
    {i₀ r m : ℕ} (hi₀ : 1 ≤ i₀) (hir : i₀ ≤ r) (hm : 1 ≤ m) (hrm : r + m - 1 ≤ N)
    {lam b : ℝ} (hmean : ∀ k : Fin N, i₀ ≤ (k : ℕ) + 1 → lam ≤ ∫ ω, S k ω ∂P) :
    P.real {ω | (∑ t ∈ Finset.Icc r (r + m - 1), liftFinSeq (fun k ↦ S k ω) t) ≤ b} ≤
      Real.exp (- (max 0 ((m : ℝ) * lam - b)) ^ 2 / (2 * (m : ℝ))) := by
  by_cases hpos : (m : ℝ) * lam - b ≤ 0
  · rw [max_eq_left hpos]; simp [measureReal_le_one]
  · have hge0 : 0 ≤ (m : ℝ) * lam - b := (not_le.mp hpos).le
    rw [max_eq_right hge0]
    let I : Finset (Fin N) :=
      Finset.univ.filter (fun k : Fin N ↦ r ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ r + m - 1)
    have hcard : I.card = m := by
      have hbij : I.card = (Finset.Icc r (r + m - 1)).card := by
        refine Finset.card_bij (fun k _ ↦ (k : ℕ) + 1) ?_ ?_ ?_
        · intro k hk; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Finset.mem_Icc.mpr hk
        · intro _ _ _ _ heq; exact Fin.ext (Nat.succ.inj heq)
        · intro t ht; rcases Finset.mem_Icc.mp ht with ⟨hrt, htr⟩
          exact ⟨⟨t - 1, by omega⟩, by simp [I]; omega, by dsimp only; omega⟩
      rw [hbij, Nat.card_Icc]; omega
    let Z : Fin N → Ω → ℝ := fun k ω ↦ -(S k ω - ∫ ω', S k ω' ∂P)
    have hZ_indep : iIndepFun Z P :=
      hindep.comp (fun k x ↦ -(x - ∫ ω', S k ω' ∂P)) (fun _ ↦ (measurable_id.sub_const _).neg)
    have hZ_subG : ∀ k ∈ I, HasSubgaussianMGF (Z k) (1 : ℝ≥0) P := fun k _ ↦ by
      have hsg := hasSubgaussianMGF_of_mem_Icc (hmeas k).aemeasurable (hbdd k)
      have hparam : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by ext; norm_num
      rw [hparam] at hsg; exact hsg.neg
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep hZ_subG hge0
    have hsub : {ω | (∑ t ∈ Finset.Icc r (r + m - 1), liftFinSeq (fun k ↦ S k ω) t) ≤ b} ⊆
        {ω | (m : ℝ) * lam - b ≤ ∑ k ∈ I, Z k ω} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [sum_liftFinSeq_Icc_eq_finset _ (hi₀.trans hir) hrm] at hω
      have hsum_mean : (m : ℝ) * lam ≤ ∑ k ∈ I, ∫ ω', S k ω' ∂P :=
        calc (m : ℝ) * lam = ∑ _k ∈ I, lam := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ ≤ ∑ k ∈ I, ∫ ω', S k ω' ∂P := Finset.sum_le_sum fun k hk ↦ by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact hmean k (hir.trans hk.1)
      have hsum_Z : (∑ k ∈ I, Z k ω) = (∑ k ∈ I, ∫ ω', S k ω' ∂P) - ∑ k ∈ I, S k ω := by
        simp only [Z, Finset.sum_sub_distrib, neg_sub]
      linarith
    have hhoeff_eq : Real.exp (-((m : ℝ) * lam - b) ^ 2 / (2 * ↑(∑ _k ∈ I, (1 : ℝ≥0)))) =
        Real.exp (-((m : ℝ) * lam - b) ^ 2 / (2 * (m : ℝ))) := by
      congr 1; simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one, NNReal.coe_natCast]
    rw [hhoeff_eq] at hhoeff
    exact (measureReal_mono hsub (measure_ne_top P _)).trans hhoeff

/-- Union bound on `P.real {ω | h ≤ lowSumBlockLength ...}` over block lengths `m ≥ h` and start
indices `r ≥ i₀`. -/
theorem prob_le_lowSumBlockLength_le_fin {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} (S : Fin N → Ω → ℝ)
    (hindep : iIndepFun S P) (hmeas : ∀ k, Measurable (S k))
    (hbdd : ∀ k, ∀ᵐ ω ∂P, S k ω ∈ Set.Icc (-1 : ℝ) 1)
    {i₀ h : ℕ} (hi₀ : 1 ≤ i₀) (hh : 1 ≤ h) {lam b : ℝ}
    (hmean : ∀ k : Fin N, i₀ ≤ (k : ℕ) + 1 → lam ≤ ∫ ω, S k ω ∂P) :
    P.real {ω | h ≤ lowSumBlockLength (liftFinSeq (fun k ↦ S k ω)) i₀ N b} ≤
      ∑ m ∈ Finset.Icc h N,
        (N : ℝ) * Real.exp (- (max 0 ((m : ℝ) * lam - b)) ^ 2 / (2 * (m : ℝ))) := by
  have hsub : {ω | h ≤ lowSumBlockLength (liftFinSeq (fun k ↦ S k ω)) i₀ N b} ⊆
      ⋃ m ∈ Finset.Icc h N, ⋃ r ∈ Finset.Icc i₀ (N + 1 - m),
        {ω | (∑ t ∈ Finset.Icc r (r + m - 1), liftFinSeq (fun k ↦ S k ω) t) ≤ b} :=
    fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
      exact (le_lowSumBlockLength_iff _ i₀ N b hh).mp hω
  calc P.real {ω | h ≤ lowSumBlockLength (liftFinSeq (fun k ↦ S k ω)) i₀ N b}
      ≤ P.real (⋃ m ∈ Finset.Icc h N, ⋃ r ∈ Finset.Icc i₀ (N + 1 - m),
          {ω | (∑ t ∈ Finset.Icc r (r + m - 1), liftFinSeq (fun k ↦ S k ω) t) ≤ b}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ m ∈ Finset.Icc h N, P.real (⋃ r ∈ Finset.Icc i₀ (N + 1 - m),
          {ω | (∑ t ∈ Finset.Icc r (r + m - 1), liftFinSeq (fun k ↦ S k ω) t) ≤ b}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ Finset.Icc h N, ∑ r ∈ Finset.Icc i₀ (N + 1 - m),
          P.real {ω | (∑ t ∈ Finset.Icc r (r + m - 1), liftFinSeq (fun k ↦ S k ω) t) ≤ b} :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ Finset.Icc h N, ∑ _r ∈ Finset.Icc i₀ (N + 1 - m),
          Real.exp (- (max 0 ((m : ℝ) * lam - b)) ^ 2 / (2 * (m : ℝ))) :=
        Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun r hr ↦ by
          rcases Finset.mem_Icc.mp hm with ⟨hhm, hmN⟩
          rcases Finset.mem_Icc.mp hr with ⟨hir, hrN⟩
          exact prob_blockSum_le_exp_fin P S hindep hmeas hbdd hi₀ hir (hh.trans hhm) (by omega)
            hmean
    _ ≤ ∑ m ∈ Finset.Icc h N,
          (N : ℝ) * Real.exp (- (max 0 ((m : ℝ) * lam - b)) ^ 2 / (2 * (m : ℝ))) :=
        Finset.sum_le_sum fun m hm ↦ by
          have hm1 : 1 ≤ m := hh.trans (Finset.mem_Icc.mp hm).1
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (Real.exp_pos _).le
          calc (Finset.Icc i₀ (N + 1 - m)).card ≤ (Finset.Icc 1 N).card :=
                Finset.card_le_card fun r hr ↦ by
                  rcases Finset.mem_Icc.mp hr with ⟨hir, hrN⟩
                  exact Finset.mem_Icc.mpr ⟨hi₀.trans hir, by omega⟩
            _ = N := by simp

/-- Finite integer tail-expectation identity for `lowSumBlockLength` on a `Fin N` sample. -/
theorem integral_lowSumBlockLength_eq_sum_prob_fin {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} (S : Fin N → Ω → ℝ)
    (hmeas : ∀ k, Measurable (S k)) (i₀ : ℕ) (b : ℝ) :
    ∫ ω, (lowSumBlockLength (liftFinSeq (fun k ↦ S k ω)) i₀ N b : ℝ) ∂P =
      ∑ h ∈ Finset.Icc 1 N,
        P.real {ω | h ≤ lowSumBlockLength (liftFinSeq (fun k ↦ S k ω)) i₀ N b} := by
  let M : Ω → ℕ := fun ω ↦ lowSumBlockLength (liftFinSeq (fun k ↦ S k ω)) i₀ N b
  have hM_meas : Measurable M := measurable_lowSumBlockLength_fin S hmeas i₀ b
  let f : ℕ → Ω → ℝ := fun h ↦ ({ω | h ≤ M ω}).indicator (1 : Ω → ℝ)
  have hf_meas : ∀ h, MeasurableSet {ω | h ≤ M ω} := fun h ↦ hM_meas measurableSet_Ici
  have hf_int : ∀ h ∈ Finset.Icc 1 N, Integrable (f h) P :=
    fun h _ ↦ (integrable_const (1 : ℝ)).indicator (hf_meas h)
  have hpt : (fun ω ↦ (M ω : ℝ)) = fun ω ↦ ∑ h ∈ Finset.Icc 1 N, f h ω := by
    ext ω; have hM_le : M ω ≤ N := lowSumBlockLength_le _ i₀ N b
    have hfilt : (Finset.Icc 1 N).filter (fun h ↦ h ≤ M ω) = Finset.Icc 1 (M ω) := by
      ext h; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hM_le⟩, h2⟩⟩
    have hcard : (M ω : ℝ) = ∑ h ∈ Finset.Icc 1 N, if h ≤ M ω then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]; simp
    rw [hcard]; exact Finset.sum_congr rfl fun h _ ↦ by simp [f, Set.indicator]
  rw [hpt, integral_finsetSum _ hf_int]
  exact Finset.sum_congr rfl fun h _ ↦ integral_indicator_one (μ := P) (hf_meas h)

private theorem sum_range_succ_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    (∑ k ∈ Finset.range M, ((k : ℝ) + 1) * r ^ k) ≤ 1 / (1 - r) ^ 2 := by
  have hlin : (1 - r) * (∑ k ∈ Finset.range M, ((k : ℝ) + 1) * r ^ k) + (M : ℝ) * r ^ M =
      ∑ k ∈ Finset.range M, r ^ k := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, Nat.cast_succ, pow_succ]
      linarith [ih]
  have hgeom : (1 - r) * (∑ k ∈ Finset.range M, r ^ k) = 1 - r ^ M := by
    clear hlin; induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hrM : 0 ≤ (M : ℝ) * r ^ M := by positivity
  have hrpow : 0 ≤ r ^ M := pow_nonneg hr0 M
  have h1 : (1 - r) * (∑ k ∈ Finset.range M, ((k : ℝ) + 1) * r ^ k) ≤
      ∑ k ∈ Finset.range M, r ^ k := by linarith
  refine (le_div_iff₀ (sq_pos_of_pos h1mr)).mpr ?_
  calc (∑ k ∈ Finset.range M, ((k : ℝ) + 1) * r ^ k) * (1 - r) ^ 2
      = (1 - r) * ((1 - r) * (∑ k ∈ Finset.range M, ((k : ℝ) + 1) * r ^ k)) := by ring
    _ ≤ (1 - r) * (∑ k ∈ Finset.range M, r ^ k) := mul_le_mul_of_nonneg_left h1 h1mr.le
    _ = 1 - r ^ M := hgeom
    _ ≤ 1 := by linarith

private theorem double_sum_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (h₀ N : ℕ) :
    (∑ h ∈ Finset.Ioc h₀ N, ∑ m ∈ Finset.Icc h N, r ^ m) ≤ r ^ h₀ / (1 - r) ^ 2 := by
  have h1 : (∑ h ∈ Finset.Ioc h₀ N, ∑ m ∈ Finset.Icc h N, r ^ m) =
      ∑ h ∈ Finset.Ioc h₀ N, ∑ m ∈ Finset.Ioc h₀ N, (if h ≤ m then r ^ m else 0) :=
    Finset.sum_congr rfl fun h hh ↦ by
      rw [← Finset.sum_filter]; congr 1; ext m
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨fun ⟨hm1, hm2⟩ ↦ ⟨⟨(Finset.mem_Ioc.mp hh).1.trans_le hm1, hm2⟩, hm1⟩,
        fun ⟨⟨_, hm2⟩, hm1⟩ ↦ ⟨hm1, hm2⟩⟩
  have h2 : (∑ m ∈ Finset.Ioc h₀ N, ∑ h ∈ Finset.Ioc h₀ N, (if h ≤ m then r ^ m else 0)) =
      ∑ m ∈ Finset.Ioc h₀ N, ((m - h₀ : ℕ) : ℝ) * r ^ m :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.Ioc h₀ N).filter (fun h ↦ h ≤ m) = Finset.Ioc h₀ m := by
        ext h; simp only [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (Finset.mem_Ioc.mp hm).2⟩, h2⟩⟩
      rw [hfilt, Nat.card_Ioc]
  have hreindex : (∑ m ∈ Finset.Ioc h₀ N, ((m - h₀ : ℕ) : ℝ) * r ^ m) =
      r ^ (h₀ + 1) * ∑ k ∈ Finset.range (N - h₀), ((k : ℝ) + 1) * r ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ m - (h₀ + 1)) ?_ ?_ ?_ ?_
    · intro m hm; rcases Finset.mem_Ioc.mp hm with ⟨_, _⟩; exact Finset.mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ _; rcases Finset.mem_Ioc.mp hm₁ with ⟨h1, _⟩
      rcases Finset.mem_Ioc.mp hm₂ with ⟨h2, _⟩; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨h₀ + 1 + k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; rcases Finset.mem_Ioc.mp hm with ⟨hm0, _⟩
      have hcast : ((m - h₀ : ℕ) : ℝ) = ((m - (h₀ + 1) : ℕ) : ℝ) + 1 := by norm_cast; omega
      have hpow : r ^ m = r ^ (h₀ + 1) * r ^ (m - (h₀ + 1)) := by rw [← pow_add]; congr 1; omega
      rw [hcast, hpow]; ring
  rw [h1, Finset.sum_comm, h2, hreindex]
  calc r ^ (h₀ + 1) * ∑ k ∈ Finset.range (N - h₀), ((k : ℝ) + 1) * r ^ k
      ≤ r ^ (h₀ + 1) * (1 / (1 - r) ^ 2) := mul_le_mul_of_nonneg_left
          (sum_range_succ_mul_pow_le hr0 hr1 (N - h₀)) (pow_nonneg hr0 (h₀ + 1))
    _ ≤ r ^ h₀ * (1 / (1 - r) ^ 2) := mul_le_mul_of_nonneg_right
          ((pow_succ r h₀).symm ▸ mul_le_of_le_one_right (pow_nonneg hr0 h₀) hr1.le) (by positivity)
    _ = r ^ h₀ / (1 - r) ^ 2 := by ring

/-- Explicit-threshold suffix low-sum block bound on a `Fin N`-indexed independent sequence
(`cor:low-sum-b` with uniform threshold `lowSumThresh lam` independent of `b`). -/
theorem integral_lowSumBlockLength_le_fin {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} (S : Fin N → Ω → ℝ)
    (hindep : iIndepFun S P) (hmeas : ∀ k, Measurable (S k))
    (hbdd : ∀ k, ∀ᵐ ω ∂P, S k ω ∈ Set.Icc (-1 : ℝ) 1)
    {i₀ : ℕ} (hi₀ : 1 ≤ i₀) {lam : ℝ} (hlam : 0 < lam)
    (hmean : ∀ k : Fin N, i₀ ≤ (k : ℕ) + 1 → lam ≤ ∫ ω, S k ω ∂P)
    {b : ℝ} (hb : 0 ≤ b) (hN : lowSumThresh lam ≤ N) :
    ∫ ω, (lowSumBlockLength (liftFinSeq (fun k ↦ S k ω)) i₀ N b : ℝ) ∂P ≤
      16 / lam ^ 2 * Real.log (N : ℝ) + 2 * b / lam + 2 := by
  obtain ⟨h2N, hthresh⟩ := lowSumThresh_spec hlam hN
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by norm_cast; omega)
  let x₀ : ℝ := 16 / lam ^ 2 * Real.log (N : ℝ) + 2 * b / lam
  have hx₀ : 0 ≤ x₀ := by positivity
  let h₀ : ℕ := Nat.ceil x₀
  have hh₀_ge : x₀ ≤ (h₀ : ℝ) := Nat.le_ceil x₀
  have hh₀_lt : (h₀ : ℝ) < x₀ + 1 := Nat.ceil_lt_add_one hx₀
  let r : ℝ := Real.exp (-lam ^ 2 / 8)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hpos8 : 0 < lam ^ 2 / 8 := by positivity
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let p : ℕ → ℝ := fun h ↦ P.real {ω | h ≤ lowSumBlockLength (liftFinSeq (fun k ↦ S k ω)) i₀ N b}
  have hsplit : ∑ h ∈ Finset.Icc 1 N, p h =
      (∑ h ∈ (Finset.Icc 1 N).filter (fun h ↦ h ≤ h₀), p h) +
        (∑ h ∈ (Finset.Icc 1 N).filter (fun h ↦ h₀ < h), p h) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun h ↦ h ≤ h₀)]
    congr 2; ext h; simp
  have hhead : (∑ h ∈ (Finset.Icc 1 N).filter (fun h ↦ h ≤ h₀), p h) ≤ (h₀ : ℝ) :=
    calc (∑ h ∈ (Finset.Icc 1 N).filter (fun h ↦ h ≤ h₀), p h)
        ≤ ∑ _h ∈ (Finset.Icc 1 N).filter (fun h ↦ h ≤ h₀), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
      _ = (((Finset.Icc 1 N).filter (fun h ↦ h ≤ h₀)).card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 h₀).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card fun h hh ↦
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1,
            (Finset.mem_filter.mp hh).2⟩)
      _ = (h₀ : ℝ) := by simp
  have hterm_le : ∀ m : ℕ, h₀ < m →
      Real.exp (- (max 0 ((m : ℝ) * lam - b)) ^ 2 / (2 * (m : ℝ))) ≤ r ^ m := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le h₀).trans_lt hm
    have hlog_nonneg : 0 ≤ 16 / lam ^ 2 * Real.log (N : ℝ) := by positivity
    have hm_ge : (h₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm.le
    have h2b_mul : 2 * b ≤ (m : ℝ) * lam := (div_le_iff₀ hlam).mp (by linarith)
    have hdiff_ge : (m : ℝ) * lam / 2 ≤ (m : ℝ) * lam - b := by linarith
    have hhalf_nonneg : 0 ≤ (m : ℝ) * lam / 2 := by positivity
    have hdiff_nonneg : 0 ≤ (m : ℝ) * lam - b := by linarith
    have hsq : ((m : ℝ) * lam / 2) ^ 2 ≤ ((m : ℝ) * lam - b) ^ 2 := by nlinarith
    have hdiv : (m : ℝ) * lam ^ 2 / 8 ≤ ((m : ℝ) * lam - b) ^ 2 / (2 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc (m : ℝ) * lam ^ 2 / 8 * (2 * (m : ℝ)) = ((m : ℝ) * lam / 2) ^ 2 := by ring
        _ ≤ ((m : ℝ) * lam - b) ^ 2 := hsq
    rw [max_eq_right hdiff_nonneg, neg_div, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  have hrpow_le : r ^ h₀ ≤ ((N : ℝ) ^ 2)⁻¹ := by
    have hb_nonneg : 0 ≤ 2 * b / lam := by positivity
    have h16_le : 16 / lam ^ 2 * Real.log (N : ℝ) ≤ (h₀ : ℝ) := by linarith
    have harg_le : (h₀ : ℝ) * (-lam ^ 2 / 8) ≤ -2 * Real.log (N : ℝ) :=
      calc (h₀ : ℝ) * (-lam ^ 2 / 8) ≤ (16 / lam ^ 2 * Real.log (N : ℝ)) * (-lam ^ 2 / 8) :=
            mul_le_mul_of_nonpos_right h16_le (by linarith)
        _ = -2 * Real.log (N : ℝ) := by field_simp; ring
    have hexp_N : Real.exp (-2 * Real.log (N : ℝ)) = ((N : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) * Real.log (N : ℝ) = -(((2 : ℕ) : ℝ) * Real.log (N : ℝ)) by norm_num,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [← Real.exp_nat_mul, ← hexp_N]; exact Real.exp_le_exp.mpr harg_le
  have htail : (∑ h ∈ (Finset.Icc 1 N).filter (fun h ↦ h₀ < h), p h) ≤ 1 := by
    rw [show (Finset.Icc 1 N).filter (fun h ↦ h₀ < h) = Finset.Ioc h₀ N by
      ext h; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega]
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    calc (∑ h ∈ Finset.Ioc h₀ N, p h)
        ≤ ∑ h ∈ Finset.Ioc h₀ N, ∑ m ∈ Finset.Icc h N,
            (N : ℝ) * Real.exp (- (max 0 ((m : ℝ) * lam - b)) ^ 2 / (2 * (m : ℝ))) :=
          Finset.sum_le_sum fun h hh ↦ prob_le_lowSumBlockLength_le_fin P S hindep hmeas hbdd hi₀
            (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le h₀) (Finset.mem_Ioc.mp hh).1)) hmean
      _ ≤ ∑ h ∈ Finset.Ioc h₀ N, ∑ m ∈ Finset.Icc h N, (N : ℝ) * r ^ m :=
          Finset.sum_le_sum fun h hh ↦ Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
            (hterm_le m (lt_of_lt_of_le (Finset.mem_Ioc.mp hh).1 (Finset.mem_Icc.mp hm).1))
            (Nat.cast_nonneg N)
      _ = (N : ℝ) * ∑ h ∈ Finset.Ioc h₀ N, ∑ m ∈ Finset.Icc h N, r ^ m := by
          simp only [Finset.mul_sum]
      _ ≤ (N : ℝ) * (r ^ h₀ / (1 - r) ^ 2) :=
          mul_le_mul_of_nonneg_left (double_sum_pow_le hr0 hr1 h₀ N) (Nat.cast_nonneg N)
      _ ≤ (N : ℝ) * (((N : ℝ) ^ 2)⁻¹ / (1 - r) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrpow_le (by positivity))
            (Nat.cast_nonneg N)
      _ = 1 / ((N : ℝ) * (1 - r) ^ 2) := by field_simp
      _ ≤ 1 := hthresh
  rw [integral_lowSumBlockLength_eq_sum_prob_fin P S hmeas i₀ b, hsplit]; linarith

/-- Explicit-threshold suffix low-sum block bound on a `ℕ`-indexed independent sequence
(`cor:low-sum-b` with uniform threshold `lowSumThresh lam` independent of `b`). -/
theorem integral_lowSumBlockLength_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : ℕ → Ω → ℝ)
    (hindep : iIndepFun S P) (hmeas : ∀ t, Measurable (S t))
    (hbdd : ∀ t, ∀ᵐ ω ∂P, S t ω ∈ Set.Icc (-1 : ℝ) 1)
    {i₀ n : ℕ} (hi₀ : 1 ≤ i₀) {lam : ℝ} (hlam : 0 < lam)
    (hmean : ∀ t, i₀ ≤ t → t ≤ n → lam ≤ ∫ ω, S t ω ∂P)
    {b : ℝ} (hb : 0 ≤ b) (hn : lowSumThresh lam ≤ n) :
    ∫ ω, (lowSumBlockLength (fun t ↦ S t ω) i₀ n b : ℝ) ∂P ≤
      16 / lam ^ 2 * Real.log (n : ℝ) + 2 * b / lam + 2 := by
  let Sfin : Fin n → Ω → ℝ := fun k ω ↦ S ((k : ℕ) + 1) ω
  have hindep_fin : iIndepFun Sfin P :=
    hindep.precomp (fun k₁ k₂ heq ↦ Fin.ext (Nat.succ.inj heq))
  have heq : (fun ω ↦ (lowSumBlockLength (fun t ↦ S t ω) i₀ n b : ℝ)) =
      fun ω ↦ (lowSumBlockLength (liftFinSeq (fun k ↦ Sfin k ω)) i₀ n b : ℝ) := by
    ext ω; congr 1
    refine lowSumBlockLength_congr b fun t ht1 htn ↦ ?_
    have hmem : 1 ≤ t ∧ t ≤ n := ⟨hi₀.trans ht1, htn⟩
    rw [liftFinSeq_def]; split_ifs; simp only [Sfin]; congr 1; omega
  rw [heq]
  exact integral_lowSumBlockLength_le_fin P Sfin hindep_fin (fun k ↦ hmeas ((k : ℕ) + 1))
    (fun k ↦ hbdd ((k : ℕ) + 1)) hi₀ hlam (fun k hk ↦ hmean ((k : ℕ) + 1) hk k.isLt) hb hn

/-- **Suffix low-sum block bound** (`cor:low-sum-b`):
for independent bounded random variables $S_t \in [-1, 1]$ a.s.\ with suffix mean drift
$\mathbb{E}[S_t] \ge \lambda > 0$ for all $t \ge i_0$, for all sufficiently large $n$ and any
$b \ge 0$, $\mathbb{E}[M_{i_0}^{(b)}(n)] \le
\frac{16}{\lambda^2} \log n + \frac{2b}{\lambda} + 2$. -/
theorem cor_low_sum_b {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : ℕ → Ω → ℝ)
    (hindep : iIndepFun S P) (hmeas : ∀ t, Measurable (S t))
    (hbdd : ∀ t, ∀ᵐ ω ∂P, S t ω ∈ Set.Icc (-1 : ℝ) 1)
    {i₀ : ℕ} (hi₀ : 1 ≤ i₀) {lam : ℝ} (hlam : 0 < lam)
    (hmean : ∀ t, i₀ ≤ t → lam ≤ ∫ ω, S t ω ∂P)
    {b : ℝ} (hb : 0 ≤ b) :
    ∀ᶠ n in Filter.atTop,
      ∫ ω, (lowSumBlockLength (fun t ↦ S t ω) i₀ n b : ℝ) ∂P ≤
        16 / lam ^ 2 * Real.log (n : ℝ) + 2 * b / lam + 2 :=
  Filter.eventually_atTop.mpr ⟨lowSumThresh lam, fun m hm ↦
    integral_lowSumBlockLength_le P S hindep hmeas hbdd hi₀ hlam (n := m)
      (fun t ht _ ↦ hmean t ht) hb hm⟩

end LowSumBlockBounds

section InteriorCrossing

variable {𝒳 𝒴 𝒜 : Type*}

/-- Leave-one-out empirical baseline violation rate
$\hat{p}_{0,-i} := \frac{1}{N - 1} \sum_{k \in [N] \setminus \{i\}} I_k^0$. -/
def looBaselineRate (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1)) : ℝ :=
  (∑ k ∈ Finset.univ.erase i, baselineViolInd π₀ ℓ c (X k) (Y k)) / (n : ℝ)

theorem looBaselineRate_def (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin (n + 1) → 𝒳) (Y : Fin (n + 1) → 𝒴) (i : Fin (n + 1)) :
    looBaselineRate π₀ ℓ c X Y i =
      (∑ k ∈ Finset.univ.erase i, baselineViolInd π₀ ℓ c (X k) (Y k)) / (n : ℝ) := rfl

/-- Leave-one-out interior crossing event
$E_{\mathrm{int},-i} := \{\hat{p}_{0,-i} > \varepsilon + \xi / 2\}$. -/
def interiorEvent {Ω : Type*} (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε ξ : ℝ)
    {n : ℕ} (X : Fin (n + 1) → Ω → 𝒳) (Y : Fin (n + 1) → Ω → 𝒴)
    (i : Fin (n + 1)) : Set Ω :=
  {ω | ε + ξ / 2 < looBaselineRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) i}

theorem interiorEvent_def {Ω : Type*} (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε ξ : ℝ)
    {n : ℕ} (X : Fin (n + 1) → Ω → 𝒳) (Y : Fin (n + 1) → Ω → 𝒴) (i : Fin (n + 1)) :
    interiorEvent π₀ ℓ c ε ξ X Y i =
      {ω | ε + ξ / 2 < looBaselineRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) i} := rfl

@[simp]
theorem mem_interiorEvent_iff {Ω : Type*} (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε ξ : ℝ)
    {n : ℕ} (X : Fin (n + 1) → Ω → 𝒳) (Y : Fin (n + 1) → Ω → 𝒴) (i : Fin (n + 1)) (ω : Ω) :
    ω ∈ interiorEvent π₀ ℓ c ε ξ X Y i ↔
      ε + ξ / 2 < looBaselineRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) i := Iff.rfl

/-- Simultaneous interior crossing event
$E_{\mathrm{int}} := \bigcap_{i \in [N]} E_{\mathrm{int},-i}$. -/
def allInteriorEvent {Ω : Type*} (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε ξ : ℝ)
    {n : ℕ} (X : Fin (n + 1) → Ω → 𝒳) (Y : Fin (n + 1) → Ω → 𝒴) : Set Ω :=
  ⋂ i : Fin (n + 1), interiorEvent π₀ ℓ c ε ξ X Y i

theorem allInteriorEvent_def {Ω : Type*} (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε ξ : ℝ)
    {n : ℕ} (X : Fin (n + 1) → Ω → 𝒳) (Y : Fin (n + 1) → Ω → 𝒴) :
    allInteriorEvent π₀ ℓ c ε ξ X Y = ⋂ i : Fin (n + 1), interiorEvent π₀ ℓ c ε ξ X Y i := rfl

@[simp]
theorem mem_allInteriorEvent_iff {Ω : Type*} (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε ξ : ℝ)
    {n : ℕ} (X : Fin (n + 1) → Ω → 𝒳) (Y : Fin (n + 1) → Ω → 𝒴) (ω : Ω) :
    ω ∈ allInteriorEvent π₀ ℓ c ε ξ X Y ↔
      ∀ i : Fin (n + 1), ε + ξ / 2 < looBaselineRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) i :=
  Set.mem_iInter

/-- Explicit threshold on $N = n + 1$ ensuring right-endpoint rank exclusion on
$E_{\mathrm{int}}$: $N \ge \max(2, \lceil 2\varepsilon / \xi \rceil + 1)$. -/
def interiorRankThresh (ε ξ : ℝ) : ℕ := max 2 (Nat.ceil (2 * ε / ξ) + 1)

theorem interiorRankThresh_def (ε ξ : ℝ) :
    interiorRankThresh ε ξ = max 2 (Nat.ceil (2 * ε / ξ) + 1) := rfl

theorem two_le_interiorRankThresh (ε ξ : ℝ) : 2 ≤ interiorRankThresh ε ξ := le_max_left _ _

theorem interiorRankThresh_spec {ε ξ : ℝ} (hξ : 0 < ξ) {n : ℕ}
    (hn : interiorRankThresh ε ξ ≤ n + 1) : 1 ≤ n ∧ ε ≤ (n : ℝ) * ξ / 2 := by
  have h2 : 2 ≤ n + 1 := (two_le_interiorRankThresh ε ξ).trans hn
  have hdiv : 2 * ε / ξ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by
    have := (le_max_right 2 _).trans hn; omega))
  have hmul : 2 * ε ≤ (n : ℝ) * ξ := (div_le_iff₀ hξ).mp hdiv
  exact ⟨by omega, by linarith⟩

theorem measurableSet_interiorEvent {Ω : Type*} [MeasurableSpace Ω]
    (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε ξ : ℝ)
    {n : ℕ} (X : Fin (n + 1) → Ω → 𝒳) (Y : Fin (n + 1) → Ω → 𝒴)
    (hmeas : ∀ i, Measurable (fun ω ↦ baselineViolInd π₀ ℓ c (X i ω) (Y i ω)))
    (i : Fin (n + 1)) : MeasurableSet (interiorEvent π₀ ℓ c ε ξ X Y i) :=
  measurableSet_lt measurable_const
    ((Finset.measurable_sum (Finset.univ.erase i) fun k _ ↦ hmeas k).div_const _)

theorem measurableSet_allInteriorEvent {Ω : Type*} [MeasurableSpace Ω]
    (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε ξ : ℝ)
    {n : ℕ} (X : Fin (n + 1) → Ω → 𝒳) (Y : Fin (n + 1) → Ω → 𝒴)
    (hmeas : ∀ i, Measurable (fun ω ↦ baselineViolInd π₀ ℓ c (X i ω) (Y i ω))) :
    MeasurableSet (allInteriorEvent π₀ ℓ c ε ξ X Y) :=
  MeasurableSet.iInter (measurableSet_interiorEvent π₀ ℓ c ε ξ X Y hmeas)

private theorem baselineViolInd_mem_Icc (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    (x : 𝒳) (y : 𝒴) : baselineViolInd π₀ ℓ c x y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [baselineViolInd_def]; split_ifs <;> norm_num

/-- Hoeffding tail bound for each leave-one-out interior event:
$\mathbb{P}(E_{\mathrm{int},-i}^c) \le \exp(-(N - 1)\xi^2 / 2)$. -/
theorem prob_compl_interiorEvent_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {n : ℕ} (hn : 1 ≤ n) (X : Fin (n + 1) → Ω → 𝒳) (Y : Fin (n + 1) → Ω → 𝒴)
    (hmeas : ∀ i, Measurable (fun ω ↦ baselineViolInd π₀ ℓ c (X i ω) (Y i ω)))
    (hindep : iIndepFun (fun i ω ↦ baselineViolInd π₀ ℓ c (X i ω) (Y i ω)) P)
    (hmean : ∀ i, ε + ξ ≤ ∫ ω, baselineViolInd π₀ ℓ c (X i ω) (Y i ω) ∂P)
    (i : Fin (n + 1)) :
    P.real (interiorEvent π₀ ℓ c ε ξ X Y i)ᶜ ≤ Real.exp (- (n : ℝ) * ξ ^ 2 / 2) := by
  let I0 : Fin (n + 1) → Ω → ℝ := fun k ω ↦ baselineViolInd π₀ ℓ c (X k ω) (Y k ω)
  let Z : Fin (n + 1) → Ω → ℝ := fun k ω ↦ -(I0 k ω - ∫ ω', I0 k ω' ∂P)
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun k x ↦ -(x - ∫ ω', I0 k ω' ∂P)) (fun _ ↦ (measurable_id.sub_const _).neg)
  have hZ_subG : ∀ k ∈ Finset.univ.erase i, HasSubgaussianMGF (Z k) ((1 / 2 : ℝ≥0) ^ 2) P :=
    fun k _ ↦ by
      have hIcc : ∀ᵐ ω ∂P, I0 k ω ∈ Set.Icc (0 : ℝ) 1 :=
        Eventually.of_forall fun ω ↦ baselineViolInd_mem_Icc π₀ ℓ c (X k ω) (Y k ω)
      have hsg := hasSubgaussianMGF_of_mem_Icc (hmeas k).aemeasurable hIcc
      have hparam : (‖(1 : ℝ) - (0 : ℝ)‖₊ / 2) ^ 2 = (1 / 2 : ℝ≥0) ^ 2 := by ext; norm_num
      rw [hparam] at hsg; exact hsg.neg
  have hcard : (Finset.univ.erase i : Finset (Fin (n + 1))).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep hZ_subG
    (ε := (n : ℝ) * ξ / 2) (by positivity)
  have hsub : (interiorEvent π₀ ℓ c ε ξ X Y i)ᶜ ⊆
      {ω | (n : ℝ) * ξ / 2 ≤ ∑ k ∈ Finset.univ.erase i, Z k ω} := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, mem_interiorEvent_iff, not_lt, Set.mem_ofPred_eq,
      looBaselineRate_def] at hω ⊢
    have hsum_le : (∑ k ∈ Finset.univ.erase i, I0 k ω) ≤ (n : ℝ) * (ε + ξ / 2) := by
      have := (div_le_iff₀ hn_pos).mp hω; linarith
    have hsum_mean : (n : ℝ) * (ε + ξ) ≤ ∑ k ∈ Finset.univ.erase i, ∫ ω', I0 k ω' ∂P :=
      calc (n : ℝ) * (ε + ξ) = ∑ _k ∈ Finset.univ.erase i, (ε + ξ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.univ.erase i, ∫ ω', I0 k ω' ∂P := Finset.sum_le_sum fun k _ ↦ hmean k
    have hsum_Z : (∑ k ∈ Finset.univ.erase i, Z k ω) =
        (∑ k ∈ Finset.univ.erase i, ∫ ω', I0 k ω' ∂P) - ∑ k ∈ Finset.univ.erase i, I0 k ω := by
      simp only [Z, Finset.sum_sub_distrib, neg_sub]
    linarith
  have hexp_eq :
      Real.exp (-((n : ℝ) * ξ / 2) ^ 2 / (2 * ↑(∑ _k ∈ Finset.univ.erase i, (1 / 2 : ℝ≥0) ^ 2))) =
      Real.exp (- (n : ℝ) * ξ ^ 2 / 2) := by
    congr 1; simp only [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; field_simp
  rw [hexp_eq] at hhoeff; exact (measureReal_mono hsub (measure_ne_top P _)).trans hhoeff

/-- Simultaneous interior crossing probability bound (`lem:Eint-all-high-prob`, part 1):
$\mathbb{P}(E_{\mathrm{int}}^c) \le (n + 1) \exp(-n \xi^2 / 2)$. -/
theorem prob_compl_allInteriorEvent_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {n : ℕ} (hn : 1 ≤ n) (X : Fin (n + 1) → Ω → 𝒳) (Y : Fin (n + 1) → Ω → 𝒴)
    (hmeas : ∀ i, Measurable (fun ω ↦ baselineViolInd π₀ ℓ c (X i ω) (Y i ω)))
    (hindep : iIndepFun (fun i ω ↦ baselineViolInd π₀ ℓ c (X i ω) (Y i ω)) P)
    (hmean : ∀ i, ε + ξ ≤ ∫ ω, baselineViolInd π₀ ℓ c (X i ω) (Y i ω) ∂P) :
    P.real (allInteriorEvent π₀ ℓ c ε ξ X Y)ᶜ ≤
      (n + 1 : ℝ) * Real.exp (- (n : ℝ) * ξ ^ 2 / 2) := by
  have hcompl : (allInteriorEvent π₀ ℓ c ε ξ X Y)ᶜ =
      ⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))), (interiorEvent π₀ ℓ c ε ξ X Y i)ᶜ := by
    rw [allInteriorEvent_def, Set.compl_iInter]; simp only [Finset.mem_univ, Set.iUnion_true]
  calc P.real (allInteriorEvent π₀ ℓ c ε ξ X Y)ᶜ
      = P.real (⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))),
          (interiorEvent π₀ ℓ c ε ξ X Y i)ᶜ) := by rw [hcompl]
    _ ≤ ∑ i : Fin (n + 1), P.real (interiorEvent π₀ ℓ c ε ξ X Y i)ᶜ :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i : Fin (n + 1), Real.exp (- (n : ℝ) * ξ ^ 2 / 2) := Finset.sum_le_sum fun i _ ↦
        prob_compl_interiorEvent_le P π₀ ℓ c ε hξ hn X Y hmeas hindep hmean i
    _ = (n + 1 : ℝ) * Real.exp (- (n : ℝ) * ξ ^ 2 / 2) := by
        simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add]

private theorem sum_erase_eq_n_mul_sum {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∑ i : Fin (n + 1), ∑ k ∈ Finset.univ.erase i, f k) = (n : ℝ) * ∑ k : Fin (n + 1), f k := by
  simp_rw [fun i ↦ Finset.sum_erase_eq_sub (a := i) (f := f) (Finset.mem_univ i),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]; ring

private theorem sum_succAbove_eq_sum_erase {n : ℕ} (i : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    (∑ k : Fin n, f (i.succAbove k)) = ∑ k ∈ Finset.univ.erase i, f k := by
  have h1 := Fin.sum_univ_succAbove f i
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i); linarith

private theorem sum_baseline_gt_of_interior (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε ξ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (hξ : 0 < ξ) (hε : ε ≤ (n : ℝ) * ξ / 2)
    (x : Fin (n + 1) → 𝒳) (y : Fin (n + 1) → 𝒴)
    (hint : ∀ i : Fin (n + 1), ε + ξ / 2 < looBaselineRate π₀ ℓ c x y i) :
    (n + 2 : ℝ) * ε < ∑ k : Fin (n + 1), baselineViolInd π₀ ℓ c (x k) (y k) := by
  let f : Fin (n + 1) → ℝ := fun k ↦ baselineViolInd π₀ ℓ c (x k) (y k)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm : ∀ i : Fin (n + 1), (n : ℝ) * (ε + ξ / 2) < ∑ k ∈ Finset.univ.erase i, f k :=
    fun i ↦ by have hi := hint i; rw [looBaselineRate_def, lt_div_iff₀ hn_pos] at hi; linarith
  have hsum_lt : (n + 1 : ℝ) * ((n : ℝ) * (ε + ξ / 2)) <
      ∑ i : Fin (n + 1), ∑ k ∈ Finset.univ.erase i, f k := by
    simpa [Finset.sum_const, nsmul_eq_mul, Nat.cast_add] using
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ hterm i)
  rw [sum_erase_eq_n_mul_sum] at hsum_lt
  have hlt : (n + 1 : ℝ) * (ε + ξ / 2) < ∑ k : Fin (n + 1), f k := by nlinarith
  have hge : (n + 2 : ℝ) * ε ≤ (n + 1 : ℝ) * (ε + ξ / 2) := by nlinarith
  linarith

private theorem selectThreshold_lt_max_of_sum_gt
    (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    {M : ℕ} (hM : 1 ≤ M) (x' : Fin M → 𝒳) (y' : Fin M → 𝒴)
    (hs : Function.Injective (fun k ↦ ΔHat (x' k)))
    (hspos : ∀ k, 0 < ΔHat (x' k)) (hs1 : ∀ k, ΔHat (x' k) ≤ 1)
    (hsum : (M + 1 : ℝ) * ε < ∑ k : Fin M, baselineViolInd π₀ ℓ c (x' k) (y' k)) :
    ∃ kMax : Fin M, selectThreshold π₀ πHat ΔHat ℓ c x' y' ε <
      ExtThreshold.ofReal (ΔHat (x' kMax)) := by
  obtain ⟨kMax, _, hkMax⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin M ↦ ΔHat (x' k)) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let t : ExtThreshold := ExtThreshold.ofReal (ΔHat (x' kMax))
  have ht_pos : ExtThreshold.zero < t := by
    rw [ExtThreshold.zero_def, ExtThreshold.ofReal_lt_ofReal_iff le_rfl zero_le_one
      (hspos kMax).le (hs1 kMax)]; exact hspos kMax
  refine ⟨kMax, selectThreshold_lt_of_forall_infeasible π₀ πHat ΔHat ℓ c x' y' ε ht_pos ?_⟩
  intro τ hτ_grid htτ
  rw [thresholdGrid_def] at hτ_grid
  rcases Finset.mem_insert.mp hτ_grid with rfl | hτ'
  · exact absurd ht_pos (not_lt.mpr htτ)
  · rcases Finset.mem_insert.mp hτ' with rfl | hτ''
    · rw [bumpedEmpRisk_def]
      have hloss : (∑ k : Fin M, violationLoss π₀ πHat ΔHat ℓ c (⊤ : ExtThreshold) (x' k) (y' k)) =
          ∑ k : Fin M, baselineViolInd π₀ ℓ c (x' k) (y' k) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [violationLoss_top, baselineViolInd_def]
      rw [hloss, lt_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
      have hden : (M : ℝ) + 1 = (M + 1 : ℝ) := by ring
      rw [hden]; linarith
    · rcases Finset.mem_image.mp hτ'' with ⟨k₀, _, rfl⟩
      have hk₀_eq : k₀ = kMax := by
        by_contra hne_k
        have hτ_lt : ExtThreshold.ofReal (ΔHat (x' k₀)) < t :=
          (ExtThreshold.ofReal_lt_ofReal_iff (hspos k₀).le (hs1 k₀)
            (hspos kMax).le (hs1 kMax)).mpr
            (lt_of_le_of_ne (hkMax k₀ (Finset.mem_univ k₀)) fun heq ↦ hne_k (hs heq))
        exact absurd hτ_lt (not_lt.mpr htτ)
      rw [hk₀_eq]
      have hdiff_le : (∑ k : Fin M, baselineViolInd π₀ ℓ c (x' k) (y' k)) -
          (∑ k : Fin M, violationLoss π₀ πHat ΔHat ℓ c t (x' k) (y' k)) ≤ 1 := by
        rw [← Finset.sum_sub_distrib]
        calc (∑ k : Fin M, (baselineViolInd π₀ ℓ c (x' k) (y' k) -
              violationLoss π₀ πHat ΔHat ℓ c t (x' k) (y' k)))
            = ∑ k : Fin M, if k = kMax then baselineViolInd π₀ ℓ c (x' k) (y' k) -
                violationLoss π₀ πHat ΔHat ℓ c t (x' k) (y' k) else 0 :=
              Finset.sum_congr rfl fun k _ ↦ by
                by_cases hk : k = kMax
                · simp [hk]
                · simp only [hk, ↓reduceIte]
                  have hof_lt : ExtThreshold.ofReal (ΔHat (x' k)) < t :=
                    (ExtThreshold.ofReal_lt_ofReal_iff (hspos k).le (hs1 k)
                      (hspos kMax).le (hs1 kMax)).mpr
                      (lt_of_le_of_ne (hkMax k (Finset.mem_univ k)) fun heq ↦ hk (hs heq))
                  rw [violationLoss_eq_fallback_add_drift,
                    ite_eq_left_iff.mpr (fun hn ↦ absurd hof_lt hn), driftVar_def]; ring
          _ = baselineViolInd π₀ ℓ c (x' kMax) (y' kMax) -
                violationLoss π₀ πHat ΔHat ℓ c t (x' kMax) (y' kMax) := by simp
          _ ≤ 1 := by
            have hb1 := (baselineViolInd_mem_Icc π₀ ℓ c (x' kMax) (y' kMax)).2
            have hv0 := violationLoss_nonneg π₀ πHat ΔHat ℓ c t (x' kMax) (y' kMax)
            linarith
      rw [bumpedEmpRisk_def, lt_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
      have hden : (M : ℝ) + 1 = (M + 1 : ℝ) := by ring
      rw [hden]; linarith

private theorem gridRank_lt_of_lt_max
    (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ)
    {n M : ℕ} (s : Fin (n + 1) → ℝ) (hs : Function.Injective s)
    (hspos : ∀ m, 0 < s m) (hs1 : ∀ m, s m ≤ 1)
    (x' : Fin M → 𝒳) (y' : Fin M → 𝒴) (f : Fin M → Fin (n + 1))
    (hf : ∀ k, ΔHat (x' k) = s (f k)) (kMax : Fin M)
    (hlt : selectThreshold π₀ πHat ΔHat ℓ c x' y' ε < ExtThreshold.ofReal (ΔHat (x' kMax))) :
    gridRank s (selectThreshold π₀ πHat ΔHat ℓ c x' y' ε) < n + 1 := by
  have hsel_grid := selectThreshold_mem_thresholdGrid π₀ πHat ΔHat ℓ c x' y' ε
  rw [thresholdGrid_def] at hsel_grid
  rcases Finset.mem_insert.mp hsel_grid with h0 | hsel'
  · rw [h0, gridRank_zero s hspos hs1]; exact Nat.succ_pos n
  · rcases Finset.mem_insert.mp hsel' with htop | hsel''
    · rw [htop] at hlt; exact absurd hlt (not_lt.mpr le_top)
    · rcases Finset.mem_image.mp hsel'' with ⟨k, _, hk⟩
      rw [← hk, hf k, gridRank_ofReal s hs (fun m ↦ (hspos m).le) hs1 (f k)]
      rw [← hk, hf k, hf kMax] at hlt
      have hs_lt : s (f k) < s (f kMax) :=
        (ExtThreshold.ofReal_lt_ofReal_iff (hspos _).le (hs1 _) (hspos _).le (hs1 _)).mp hlt
      exact lt_of_lt_of_le
        ((lt_iff_obsRank_lt s hs (f k) (f kMax)).mp hs_lt) (obsRank_le s (f kMax))

/-- Deterministic right-endpoint exclusion for `augRank` on the interior event:
$\hat{j} < n + 1$ whenever $\varepsilon \le n\xi / 2$ and scores are pairwise distinct
in $(0, 1]$. -/
theorem augRank_lt_of_interior (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ)
    (c ε ξ : ℝ) {n : ℕ} (hn : 1 ≤ n) (hξ : 0 < ξ) (hε : ε ≤ (n : ℝ) * ξ / 2)
    (x : Fin (n + 1) → 𝒳) (y : Fin (n + 1) → 𝒴)
    (hs : Function.Injective (fun k ↦ ΔHat (x k)))
    (hspos : ∀ k, 0 < ΔHat (x k)) (hs1 : ∀ k, ΔHat (x k) ≤ 1)
    (hint : ∀ i : Fin (n + 1), ε + ξ / 2 < looBaselineRate π₀ ℓ c x y i) :
    augRank π₀ πHat ΔHat ℓ c x y ε < n + 1 := by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (x k)
  have hsum_gt := sum_baseline_gt_of_interior π₀ ℓ c ε ξ hn hξ hε x y hint
  have hsum_cast : (((n + 1 : ℕ) : ℝ) + 1) * ε <
      ∑ k : Fin (n + 1), baselineViolInd π₀ ℓ c (x k) (y k) := by
    rw [Nat.cast_add, Nat.cast_one]; linarith
  obtain ⟨kMax, hlt_t⟩ := selectThreshold_lt_max_of_sum_gt π₀ πHat ΔHat ℓ c ε
    (Nat.succ_pos n) x y hs hspos hs1 hsum_cast
  rw [augRank_def]
  exact gridRank_lt_of_lt_max π₀ πHat ΔHat ℓ c ε s hs hspos hs1 x y id (fun _ ↦ rfl) kMax hlt_t

/-- Deterministic right-endpoint exclusion for `looRank` on the interior event:
$\hat{j}_{-i} < n + 1$ for all $i$ whenever $\varepsilon \le n\xi / 2$ and scores are pairwise
distinct in $(0, 1]$. -/
theorem looRank_lt_of_interior (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ)
    (c ε ξ : ℝ) {n : ℕ} (hn : 1 ≤ n) (hε : ε ≤ (n : ℝ) * ξ / 2)
    (x : Fin (n + 1) → 𝒳) (y : Fin (n + 1) → 𝒴)
    (hs : Function.Injective (fun k ↦ ΔHat (x k)))
    (hspos : ∀ k, 0 < ΔHat (x k)) (hs1 : ∀ k, ΔHat (x k) ≤ 1)
    (hint : ∀ i : Fin (n + 1), ε + ξ / 2 < looBaselineRate π₀ ℓ c x y i) :
    ∀ i : Fin (n + 1), looRank π₀ πHat ΔHat ℓ c x y ε i < n + 1 := fun i ↦ by
  let s : Fin (n + 1) → ℝ := fun k ↦ ΔHat (x k)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_loo : (n + 1 : ℝ) * ε <
      ∑ k : Fin n, baselineViolInd π₀ ℓ c ((x ∘ i.succAbove) k) ((y ∘ i.succAbove) k) := by
    simp only [Function.comp_apply]
    rw [sum_succAbove_eq_sum_erase i (fun k ↦ baselineViolInd π₀ ℓ c (x k) (y k))]
    have hi := hint i; rw [looBaselineRate_def, lt_div_iff₀ hn_pos] at hi
    have hmul_le : (n + 1 : ℝ) * ε ≤ (n : ℝ) * (ε + ξ / 2) := by nlinarith
    linarith
  obtain ⟨kMax, hlt_t⟩ := selectThreshold_lt_max_of_sum_gt π₀ πHat ΔHat ℓ c ε hn
    (x ∘ i.succAbove) (y ∘ i.succAbove) (hs.comp Fin.succAbove_right_injective)
    (fun k ↦ hspos _) (fun k ↦ hs1 _) hsum_loo
  rw [looRank_def]
  exact gridRank_lt_of_lt_max π₀ πHat ΔHat ℓ c ε s hs hspos hs1
    (x ∘ i.succAbove) (y ∘ i.succAbove) i.succAbove (fun _ ↦ rfl) kMax hlt_t

/-- Explicit-threshold deterministic rank exclusion on $E_{\mathrm{int}}$:
when $N = n + 1 \ge \mathrm{interiorRankThresh}\,\varepsilon\,\xi$, both $\hat{j} < n + 1$ and
$\hat{j}_{-i} < n + 1$ for all $i$. -/
theorem ranks_lt_of_interior_thresh (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ)
    (c ε ξ : ℝ) {n : ℕ} (hξ : 0 < ξ) (hn : interiorRankThresh ε ξ ≤ n + 1)
    (x : Fin (n + 1) → 𝒳) (y : Fin (n + 1) → 𝒴)
    (hs : Function.Injective (fun k ↦ ΔHat (x k)))
    (hspos : ∀ k, 0 < ΔHat (x k)) (hs1 : ∀ k, ΔHat (x k) ≤ 1)
    (hint : ∀ i : Fin (n + 1), ε + ξ / 2 < looBaselineRate π₀ ℓ c x y i) :
    augRank π₀ πHat ΔHat ℓ c x y ε < n + 1 ∧
      ∀ i : Fin (n + 1), looRank π₀ πHat ΔHat ℓ c x y ε i < n + 1 := by
  obtain ⟨hn1, hε⟩ := interiorRankThresh_spec hξ hn
  exact ⟨augRank_lt_of_interior π₀ πHat ΔHat ℓ c ε ξ hn1 hξ hε x y hs hspos hs1 hint,
    looRank_lt_of_interior π₀ πHat ΔHat ℓ c ε ξ hn1 hε x y hs hspos hs1 hint⟩

/-- **Right-endpoint exclusion lemma** (`lem:Eint-all-high-prob`):
for $N = n + 1 \ge \mathrm{interiorRankThresh}\,\varepsilon\,\xi$, the complement of the
simultaneous interior crossing event satisfies
$\mathbb{P}(E_{\mathrm{int}}^c) \le (n + 1)\exp(-n\xi^2 / 2)$, and almost surely on
$E_{\mathrm{int}}$, $\hat{j} < n + 1$ and $\hat{j}_{-i} < n + 1$ for every $i$. -/
theorem lem_Eint_all_high_prob {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε ξ : ℝ)
    {n : ℕ} (hξ : 0 < ξ) (hn : interiorRankThresh ε ξ ≤ n + 1)
    (X : Fin (n + 1) → Ω → 𝒳) (Y : Fin (n + 1) → Ω → 𝒴)
    (hmeas : ∀ i, Measurable (fun ω ↦ baselineViolInd π₀ ℓ c (X i ω) (Y i ω)))
    (hindep : iIndepFun (fun i ω ↦ baselineViolInd π₀ ℓ c (X i ω) (Y i ω)) P)
    (hmean : ∀ i, ε + ξ ≤ ∫ ω, baselineViolInd π₀ ℓ c (X i ω) (Y i ω) ∂P)
    (hae : ∀ᵐ ω ∂P, Function.Injective (fun k ↦ ΔHat (X k ω)) ∧
      ∀ k, ΔHat (X k ω) ∈ Set.Ioc (0 : ℝ) 1) :
    P.real (allInteriorEvent π₀ ℓ c ε ξ X Y)ᶜ ≤
        (n + 1 : ℝ) * Real.exp (- (n : ℝ) * ξ ^ 2 / 2) ∧
      ∀ᵐ ω ∂P, ω ∈ allInteriorEvent π₀ ℓ c ε ξ X Y →
        augRank π₀ πHat ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) ε < n + 1 ∧
          ∀ i : Fin (n + 1),
            looRank π₀ πHat ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) ε i < n + 1 := by
  refine ⟨prob_compl_allInteriorEvent_le P π₀ ℓ c ε hξ.le
    (interiorRankThresh_spec hξ hn).1 X Y hmeas hindep hmean, ?_⟩
  filter_upwards [hae] with ω ⟨hinj, hIoc⟩ hω
  rw [mem_allInteriorEvent_iff] at hω
  exact ranks_lt_of_interior_thresh π₀ πHat ΔHat ℓ c ε ξ hξ hn
    (fun k ↦ X k ω) (fun k ↦ Y k ω) hinj (fun k ↦ (hIoc k).1) (fun k ↦ (hIoc k).2) hω

/-- Asymptotic (`Filter.Eventually`) version of `lem:Eint-all-high-prob` along an infinite
independent sequence $(X_k, Y_k)_{k \in \mathbb{N}}$. -/
theorem lem_Eint_all_high_prob_eventually {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c ε ξ : ℝ) (hξ : 0 < ξ)
    (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → 𝒴)
    (hmeas : ∀ k, Measurable (fun ω ↦ baselineViolInd π₀ ℓ c (X k ω) (Y k ω)))
    (hindep : iIndepFun (fun k ω ↦ baselineViolInd π₀ ℓ c (X k ω) (Y k ω)) P)
    (hmean : ∀ k, ε + ξ ≤ ∫ ω, baselineViolInd π₀ ℓ c (X k ω) (Y k ω) ∂P)
    (hae : ∀ᵐ ω ∂P, (∀ k₁ k₂ : ℕ, ΔHat (X k₁ ω) = ΔHat (X k₂ ω) → k₁ = k₂) ∧
      ∀ k, ΔHat (X k ω) ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ᶠ n in Filter.atTop,
      P.real (allInteriorEvent π₀ ℓ c ε ξ (fun k : Fin (n + 1) ↦ X k)
          (fun k : Fin (n + 1) ↦ Y k))ᶜ ≤ (n + 1 : ℝ) * Real.exp (- (n : ℝ) * ξ ^ 2 / 2) ∧
        ∀ᵐ ω ∂P, ω ∈ allInteriorEvent π₀ ℓ c ε ξ (fun k : Fin (n + 1) ↦ X k)
            (fun k : Fin (n + 1) ↦ Y k) →
          augRank π₀ πHat ΔHat ℓ c
              (fun k : Fin (n + 1) ↦ X k ω) (fun k : Fin (n + 1) ↦ Y k ω) ε < n + 1 ∧
            ∀ i : Fin (n + 1), looRank π₀ πHat ΔHat ℓ c
                (fun k : Fin (n + 1) ↦ X k ω) (fun k : Fin (n + 1) ↦ Y k ω) ε i < n + 1 := by
  refine Filter.eventually_atTop.mpr ⟨interiorRankThresh ε ξ, fun m hm ↦ ?_⟩
  refine lem_Eint_all_high_prob P π₀ πHat ΔHat ℓ c ε ξ hξ (hm.trans (Nat.le_succ m))
    (fun k : Fin (m + 1) ↦ X k) (fun k : Fin (m + 1) ↦ Y k)
    (fun k ↦ hmeas k) (hindep.precomp Fin.val_injective) (fun k ↦ hmean k) ?_
  filter_upwards [hae] with ω ⟨hinj, hIoc⟩
  exact ⟨fun k₁ k₂ h ↦ Fin.ext (hinj k₁ k₂ h), fun k ↦ hIoc k⟩

end InteriorCrossing

end

end Papers.arxiv_2605_06479
