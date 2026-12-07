module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Feng, Zheng Shi, Guanghua Yang,
   Nikolaos I. Miridakis, Shaodan Ma, Theodoros A. Tsiftsis, "Outage Performance of Cross-Packet
   HARQ", arXiv:2209.12785 (v1), https://arxiv.org/abs/2209.12785. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12785.TwoTransmissions
public import Papers.arxiv_2209_12785.GeneralTransmissions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reduced Multi-Index Series and Intended-Domain XP-HARQ Benchmarks

This module establishes the `(K - 1)`-fold reduced multi-index power series expansion for `K ≥ 2`
rounds (`\eqref{eqn:out_gen_mani}`), evaluates `hbar R 1 1` in closed form for `K = 3`, and
verifies joint satisfiability of the two-round and multi-round exact, Fox's `H`, asymptotic, and
diversity-order theorems on canonical Rayleigh block-fading channels for the rate configurations
studied in Section IV of `arXiv:2209.12785v1` (`shi_WCL2022_0705.tex`).

## Main declarations

- `outageProb_eq_tsum_orderedSimplex_init`: `(K - 1)`-fold slice reduction of the exact
  multi-index power series for `K = m + 2 ≥ 2` (`\eqref{eqn:out_gen_mani}`).
- `hbar_three_one_one`, `hbar_three_one_one_pos`: closed-form evaluation and positivity of
  `hbar R 1 1` for `K = 3`.
- `xpHarq_two_round_benchmark`, `xpHarq_two_round_rate_configs`: canonical Rayleigh product space
  verification for `K = 2` and rate configurations `R = (2, 1)`, `(2, 3)`, and `(2, 5)`.
- `xpHarq_three_round_benchmark`, `xpHarq_three_round_rate_configs`: canonical Rayleigh product
  space verification for `K = 3` and rate configurations `R = (2, 1, 0.5)` and `(2, 3, 0.5)`.

## Source correspondence

Formalizes the `(K - 1)`-fold integral form of `\eqref{eqn:out_gen_mani}` (Section III-B) and
intended-domain Rayleigh fading parameter instantiations from Section IV (`\label{NUM_RES}`) of
`arXiv:2209.12785v1` (`shi_WCL2022_0705.tex`).
-/

namespace Papers.arxiv_2209_12785

@[expose] public section

open MeasureTheory Filter

section ReducedSeriesExpansion

private lemma continuousOn_prod_set {ι X : Type*} [TopologicalSpace X] {s : Finset ι}
    {f : ι → X → ℝ} {t : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isOpen_orderedSimplex_bench {K : ℕ} (R : Fin K → ℝ) :
    IsOpen (orderedSimplex R) := by
  have heq : orderedSimplex R =
      ⋂ k : Fin K,
        ({x : Fin K → ℝ |
          (if 0 < (k : ℕ) then x ⟨k.1 - 1, (Nat.sub_le k.1 1).trans_lt k.isLt⟩ else 1) < x k} ∩
         {x : Fin K → ℝ | x k < (2 : ℝ) ^ accumRate R (k.1 + 1)}) := by
    ext x
    simp [orderedSimplex_def]
  rw [heq]
  refine isOpen_iInter_of_finite fun k ↦
    IsOpen.inter ?_ (isOpen_lt (continuous_apply k) continuous_const)
  refine isOpen_lt ?_ (continuous_apply k)
  split_ifs <;> [exact continuous_apply _; exact continuous_const]

private lemma orderedSimplex_sub_box_bench {K : ℕ} (R : Fin K → ℝ) :
    orderedSimplex R ⊆
      Set.univ.pi (fun k : Fin K ↦ Set.Icc (1 : ℝ) ((2 : ℝ) ^ accumRate R (k.1 + 1))) := by
  intro x hx k _
  rw [orderedSimplex_def] at hx
  have h1 : ∀ n : ℕ, ∀ hn : n < K, 1 < x ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hxk := (hx ⟨n, hn⟩).1
      by_cases hn0 : 0 < n
      · have hih := ih (n - 1) (Nat.sub_lt hn0 one_pos) ((Nat.sub_le n 1).trans_lt hn)
        simp only [hn0, ↓reduceIte] at hxk
        exact lt_trans hih hxk
      · simp only [hn0, ↓reduceIte] at hxk
        exact hxk
  exact ⟨(h1 k.1 k.isLt).le, (hx k).2.le⟩

/-- `(K - 1)`-fold integral form of the exact multi-index power series for `K = m + 2 ≥ 2`
XP-HARQ outage probability over independent Rayleigh fading channels (`\eqref{eqn:out_gen_mani}`).
-/
theorem outageProb_eq_tsum_orderedSimplex_init {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {γ : Fin (m + 2) → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun γ ℙ) {P : Fin (m + 2) → ℝ} (hP : ∀ k, 0 < P k)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hlaw : ∀ k, ProbabilityTheory.HasLaw (γ k) (ProbabilityTheory.expMeasure (σsq / P k)) ℙ)
    {R : Fin (m + 2) → ℝ} (hR : ∀ k, 0 < R k) :
    outageProb ℙ R γ =
      (∏ k : Fin (m + 2), (σsq / P k) * Real.exp (σsq / P k)) *
        ∑' n : Fin (m + 2) → ℕ,
          (∏ k : Fin (m + 2), (-(σsq / P k)) ^ (n k) / (Nat.factorial (n k) : ℝ)) *
            ∫ x in orderedSimplex (fun i : Fin (m + 1) ↦ R i.castSucc),
              (∏ i : Fin (m + 1),
                (x i) ^ ((n i.castSucc : ℤ) - (n i.succ : ℤ) - 1)) *
                (((2 : ℝ) ^ ((n (Fin.last (m + 1)) + 1 : ℕ) * accumRate R (m + 2)) -
                  (x (Fin.last m)) ^ (n (Fin.last (m + 1)) + 1)) /
                  (n (Fin.last (m + 1)) + 1 : ℝ)) := by
  rw [outageProb_eq_tsum_orderedSimplex (Nat.succ_pos (m + 1)) hind hP hσ hlaw hR]
  congr 1
  refine tsum_congr fun n ↦ ?_
  congr 1
  let R' : Fin (m + 1) → ℝ := fun i ↦ R i.castSucc
  have hrate_eq : ∀ k : ℕ, k ≤ m + 1 → accumRate R k = accumRate R' k := fun k hk ↦ by
    rw [accumRate_def, accumRate_def, Fin.sum_univ_castSucc]
    simp [not_lt.mpr hk]
    rfl
  let F : (Fin (m + 2) → ℝ) → ℝ := fun x ↦
    ∏ i : Fin (m + 2),
      if h : (i : ℕ) + 1 < m + 2 then
        (x i) ^ ((n i : ℤ) - (n ⟨i.1 + 1, h⟩ : ℤ) - 1)
      else
        (x i) ^ (n i)
  have hint_F : IntegrableOn F (orderedSimplex R) volume := by
    let box : Set (Fin (m + 2) → ℝ) :=
      Set.univ.pi (fun k : Fin (m + 2) ↦ Set.Icc (1 : ℝ) ((2 : ℝ) ^ accumRate R (k.1 + 1)))
    have hcont : ContinuousOn F box := by
      refine continuousOn_prod_set fun i _ ↦ ?_
      split_ifs with hi
      · exact ContinuousOn.zpow₀ (continuous_apply i).continuousOn _
          fun x hx ↦ Or.inl (zero_lt_one.trans_le (hx i (Set.mem_univ i)).1).ne'
      · exact (continuous_apply i).continuousOn.pow _
    exact (hcont.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
      (orderedSimplex_sub_box_bench R)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))
  have hint_prod : Integrable ((orderedSimplex R).indicator F ∘ e.symm) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, he.symm.integrable_comp_emb e.symm.measurableEmbedding]
    exact (integrable_indicator_iff (isOpen_orderedSimplex_bench R).measurableSet).mpr hint_F
  have hmp := he.symm.integral_comp' (g := (orderedSimplex R).indicator F)
  rw [Measure.volume_eq_prod] at hmp
  rw [← integral_indicator (isOpen_orderedSimplex_bench R).measurableSet, ← hmp,
    integral_prod_symm (fun p ↦ ((orderedSimplex R).indicator F) (e.symm p)) hint_prod]
  have hmem_iff : ∀ (t : ℝ) (x' : Fin (m + 1) → ℝ),
      e.symm (t, x') ∈ orderedSimplex R ↔
        x' ∈ orderedSimplex R' ∧ t ∈ Set.Ioo (x' (Fin.last m)) ((2 : ℝ) ^ accumRate R (m + 2)) := by
    intro t x'
    have he_cast : ∀ i : Fin (m + 1), e.symm (t, x') i.castSucc = x' i := fun i ↦ by simp [e]
    have he_last : e.symm (t, x') (Fin.last (m + 1)) = t := by simp [e]
    change (∀ k : Fin (m + 2), _) ↔ (∀ k : Fin (m + 1), _) ∧ _
    rw [Fin.forall_fin_succ']
    simp only [Set.mem_Ioo, he_last]
    have hlast_idx : (⟨((Fin.last (m + 1) : Fin (m + 2)) : ℕ) - 1,
        (Nat.sub_le _ 1).trans_lt (Fin.last (m + 1)).isLt⟩ : Fin (m + 2)) =
        (Fin.last m).castSucc := by
      ext
      simp
    have hlast_pos : 0 < ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) := Nat.succ_pos m
    have hlast_cond :
        ((if 0 < ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) then
            e.symm (t, x') ⟨((Fin.last (m + 1) : Fin (m + 2)) : ℕ) - 1,
              (Nat.sub_le _ 1).trans_lt (Fin.last (m + 1)).isLt⟩
          else 1) < t ∧
          t < (2 : ℝ) ^ accumRate R (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)) ↔
        (x' (Fin.last m) < t ∧ t < (2 : ℝ) ^ accumRate R (m + 2)) := by
      rw [ite_eq_left hlast_pos, hlast_idx, he_cast]
      rfl
    have hinit_cond : (∀ i : Fin (m + 1),
        (if 0 < ((i.castSucc : Fin (m + 2)) : ℕ) then
            e.symm (t, x') ⟨((i.castSucc : Fin (m + 2)) : ℕ) - 1,
              (Nat.sub_le _ 1).trans_lt i.castSucc.isLt⟩
          else 1) < e.symm (t, x') i.castSucc ∧
          e.symm (t, x') i.castSucc <
            (2 : ℝ) ^ accumRate R (((i.castSucc : Fin (m + 2)) : ℕ) + 1)) ↔
        (∀ i : Fin (m + 1),
          (if 0 < (i : ℕ) then x' ⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.isLt⟩ else 1) < x' i ∧
            x' i < (2 : ℝ) ^ accumRate R' (i.1 + 1)) := by
      refine forall_congr' fun i ↦ ?_
      simp only [Fin.val_castSucc]
      rw [he_cast, hrate_eq (i.1 + 1) i.isLt]
      by_cases hi : 0 < (i : ℕ)
      · have hidx : (⟨(i : ℕ) - 1,
            (Nat.sub_le _ 1).trans_lt i.castSucc.isLt⟩ : Fin (m + 2)) =
            (⟨i.1 - 1, (Nat.sub_le i.1 1).trans_lt i.isLt⟩ : Fin (m + 1)).castSucc := rfl
        rw [ite_eq_left hi, ite_eq_left hi, hidx, he_cast]
      · rw [ite_eq_right hi, ite_eq_right hi]
    rw [hlast_cond, hinit_cond, and_comm]
  have hF_eval : ∀ (t : ℝ) (x' : Fin (m + 1) → ℝ),
      F (e.symm (t, x')) =
        (∏ i : Fin (m + 1), (x' i) ^ ((n i.castSucc : ℤ) - (n i.succ : ℤ) - 1)) *
          t ^ (n (Fin.last (m + 1))) := by
    intro t x'
    have he_cast : ∀ i : Fin (m + 1), e.symm (t, x') i.castSucc = x' i := fun i ↦ by simp [e]
    have he_last : e.symm (t, x') (Fin.last (m + 1)) = t := by simp [e]
    dsimp [F]
    rw [Fin.prod_univ_castSucc]
    have hlast_f : (if h : ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1 < m + 2 then
        (e.symm (t, x') (Fin.last (m + 1))) ^
          ((n (Fin.last (m + 1)) : ℤ) -
            (n ⟨((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1, h⟩ : ℤ) - 1)
      else
        (e.symm (t, x') (Fin.last (m + 1))) ^ (n (Fin.last (m + 1)))) =
        t ^ (n (Fin.last (m + 1))) := by
      have hnot : ¬ (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1 < m + 2) := by simp
      rw [dite_eq_right hnot, he_last]
    rw [hlast_f]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : ((i.castSucc : Fin (m + 2)) : ℕ) + 1 < m + 2 := Nat.succ_lt_succ i.isLt
    have hsucc : (⟨((i.castSucc : Fin (m + 2)) : ℕ) + 1, hi⟩ : Fin (m + 2)) = i.succ := by
      ext
      simp
    rw [dite_eq_left hi, he_cast, hsucc]
  have hinner : (fun x' : Fin (m + 1) → ℝ ↦ ∫ t : ℝ,
      ((orderedSimplex R).indicator F) (e.symm (t, x')) ∂volume) =
      (orderedSimplex R').indicator
        (fun x' : Fin (m + 1) → ℝ ↦
          (∏ i : Fin (m + 1), (x' i) ^ ((n i.castSucc : ℤ) - (n i.succ : ℤ) - 1)) *
            (((2 : ℝ) ^ ((n (Fin.last (m + 1)) + 1 : ℕ) * accumRate R (m + 2)) -
              (x' (Fin.last m)) ^ (n (Fin.last (m + 1)) + 1)) /
              (n (Fin.last (m + 1)) + 1 : ℝ))) := by
    ext x'
    by_cases hx' : x' ∈ orderedSimplex R'
    · rw [Set.indicator_of_mem hx']
      have hslice : (fun t : ℝ ↦ ((orderedSimplex R).indicator F) (e.symm (t, x'))) =
          (Set.Ioo (x' (Fin.last m)) ((2 : ℝ) ^ accumRate R (m + 2))).indicator
            (fun t : ℝ ↦
              (∏ i : Fin (m + 1), (x' i) ^ ((n i.castSucc : ℤ) - (n i.succ : ℤ) - 1)) *
                t ^ (n (Fin.last (m + 1)))) := by
        ext t
        by_cases ht : t ∈ Set.Ioo (x' (Fin.last m)) ((2 : ℝ) ^ accumRate R (m + 2))
        · rw [Set.indicator_of_mem ((hmem_iff t x').mpr ⟨hx', ht⟩), Set.indicator_of_mem ht,
            hF_eval]
        · have hnot : e.symm (t, x') ∉ orderedSimplex R := by
            rw [hmem_iff]
            exact fun h ↦ ht h.2
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem ht]
      have hle : x' (Fin.last m) ≤ (2 : ℝ) ^ accumRate R (m + 2) := by
        have hx_ub : x' (Fin.last m) < (2 : ℝ) ^ accumRate R' (m + 1) := by
          rw [orderedSimplex_def] at hx'
          exact (hx' (Fin.last m)).2
        have hrate_lt : accumRate R (m + 1) < accumRate R (m + 2) :=
          accumRate_strictMonoOn hR (Nat.le_succ (m + 1)) (le_rfl : m + 2 ≤ m + 2)
            (Nat.lt_succ_self (m + 1))
        rw [← hrate_eq (m + 1) le_rfl] at hx_ub
        exact (hx_ub.trans (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hrate_lt)).le
      rw [hslice, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul, integral_pow]
      have hpow_eq : ((2 : ℝ) ^ accumRate R (m + 2)) ^ (n (Fin.last (m + 1)) + 1) =
          (2 : ℝ) ^ ((n (Fin.last (m + 1)) + 1 : ℕ) * accumRate R (m + 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
      rw [hpow_eq]
    · rw [Set.indicator_of_notMem hx', show (fun t : ℝ ↦
        ((orderedSimplex R).indicator F) (e.symm (t, x'))) = 0 from funext fun t ↦
          Set.indicator_of_notMem (f := F) (fun h ↦ hx' ((hmem_iff t x').mp h).1)]
      simp
  rw [hinner, integral_indicator (isOpen_orderedSimplex_bench R').measurableSet]

end ReducedSeriesExpansion

section ClosedFormAndBenchmarks

/-- Closed-form evaluation of `hbar R 1 1` for three-round XP-HARQ (`K = 3`). -/
theorem hbar_three_one_one (R : Fin 3 → ℝ) :
    hbar R 1 1 =
      (2 : ℝ) ^ (R 0 + R 1 + R 2) * (R 0 ^ 2 / 2 + R 0 * R 1) * Real.log 2 ^ 2 -
        (2 : ℝ) ^ (R 0 + R 1) * R 0 * Real.log 2 + ((2 : ℝ) ^ R 0 - 1) := by
  rw [hbar_eq_poly_log R (by omega) zero_lt_one]
  simp only [Nat.reduceSub, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Real.log_one, pow_zero, pow_one, mul_one, mul_zero, add_zero]
  rw [hbarCoeff_zero_eq R (by omega)]
  have hI2 : Finset.range (3 - 1) = {0, 1} := by decide
  rw [hI2]
  simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
    Finset.sum_singleton, zero_add, Nat.cast_zero, pow_one, Nat.reduceSub, Nat.cast_one]
  have hc21 : hbarCoeff R 2 1 = -(2 : ℝ) ^ (R 0 + R 1 + R 2) := by
    rw [hbarCoeff_succ_eq R (by omega) 0, hbarCoeff_self, Fin.sum_univ_three]
    ring
  have hc20 : hbarCoeff R 2 0 =
      (2 : ℝ) ^ (R 0 + R 1 + R 2) * (R 0 + R 1) * Real.log 2 - (2 : ℝ) ^ (R 0 + R 1) := by
    rw [hbarCoeff_zero_eq R (by omega)]
    simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, zero_add, Nat.cast_zero,
      pow_one]
    rw [hbarCoeff_self]
    have hsum3 : (∑ l : Fin 3, R l) = R 0 + R 1 + R 2 := by
      rw [Fin.sum_univ_three]
    have hpre2 : (∑ l : Fin 3, if (l : ℕ) < 2 then R l else 0) = R 0 + R 1 := by
      rw [Fin.sum_univ_three]
      simp
    rw [hsum3, hpre2, Real.log_rpow (by norm_num)]
    ring
  have hpre1 : (∑ l : Fin 3, if (l : ℕ) < 1 then R l else 0) = R 0 := by
    rw [Fin.sum_univ_three]
    simp
  rw [hc20, hc21, hpre1, Real.log_rpow (by norm_num) (R 0)]
  ring

/-- Strict positivity of `hbar R 1 1` for `K = 3` whenever `0 < R 0, R 1, R 2`. -/
theorem hbar_three_one_one_pos {R : Fin 3 → ℝ} (hR : ∀ k, 0 < R k) :
    0 < hbar R 1 1 :=
  hbar_one_one_pos (by omega) hR

/-- Intended-domain verification of the two-round XP-HARQ exact, Fox's `H`, asymptotic, and
diversity-order theorems on `canonicalRayleighMeasure 2 ![P₁, P₂] σsq`. -/
theorem xpHarq_two_round_benchmark {P₁ P₂ σsq R₁ R₂ c : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hσ : 0 < σsq) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hc : 0 < c) :
    let ℙ := canonicalRayleighMeasure 2 ![P₁, P₂] σsq
    let γ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun k ω ↦ ω k
    (outageProb ℙ ![R₁, R₂] γ : ℂ) =
      ((1 - Real.exp (-(σsq / P₁) * (2 ^ R₁ - 1))) *
        (1 - Real.exp (-(σsq / P₂) * (2 ^ R₂ - 1))) +
        Real.exp (-(σsq / P₂) * (2 ^ R₂ - 1)) -
        Real.exp (-(σsq / P₂) * (2 ^ (R₁ + R₂) - 1)) : ℝ) -
      Complex.exp (σsq / P₁ + σsq / P₂) *
        Complex.upperIncompleteFoxH 1 1
          ![((0 : ℂ), (-1 : ℝ), (σsq / P₂) * 2 ^ R₂)]
          ![((0 : ℂ), (1 : ℝ), (0 : ℝ))]
          c ((2 ^ (R₁ + R₂) * σsq ^ 2 / (P₁ * P₂) : ℝ) : ℂ) +
      Complex.exp (σsq / P₁ + σsq / P₂) *
        Complex.upperIncompleteFoxH 1 1
          ![((0 : ℂ), (-1 : ℝ), (σsq / P₂) * 2 ^ (R₁ + R₂))]
          ![((0 : ℂ), (1 : ℝ), (0 : ℝ))]
          c ((2 ^ (R₁ + R₂) * σsq ^ 2 / (P₁ * P₂) : ℝ) : ℂ) ∧
    0 < 2 ^ (R₁ + R₂) * R₁ * Real.log 2 - (2 ^ R₁ - 1) ∧
    diversityOrder
      (fun γbar ↦ outageProb (canonicalRayleighMeasure 2 (fun _ ↦ 1) 1) ![R₁, R₂]
        (fun k (ω : Fin 2 → ℝ) ↦ γbar * ω k)) = 2 := by
  intro ℙ γ
  have hP : ∀ k : Fin 2, 0 < (![P₁, P₂] : Fin 2 → ℝ) k := fun k ↦ by
    fin_cases k <;> simp [hP₁, hP₂]
  have _ : IsProbabilityMeasure ℙ := isProbabilityMeasure_canonicalRayleighMeasure hP hσ
  have hind : ProbabilityTheory.iIndepFun γ ℙ := iIndepFun_canonicalRayleighMeasure hP hσ
  have hlaw₀ : ProbabilityTheory.HasLaw (γ 0) (ProbabilityTheory.expMeasure (σsq / P₁)) ℙ := by
    simpa using hasLaw_canonicalRayleighMeasure hP hσ 0
  have hlaw₁ : ProbabilityTheory.HasLaw (γ 1) (ProbabilityTheory.expMeasure (σsq / P₂)) ℙ := by
    simpa using hasLaw_canonicalRayleighMeasure hP hσ 1
  exact ⟨outageProb_two_eq_foxH hind hP₁ hP₂ hσ hR₁.le hR₂.le hc hlaw₀ hlaw₁,
    two_rpow_mul_log_sub_pos hR₁ hR₂.le,
    diversityOrder_outageProb_two_canonical hR₁ hR₂.le⟩

/-- Concrete Section IV two-round rate configurations `R = (2, 1)`, `(2, 3)`, and `(2, 5)`
achieving diversity order `2` and positive high-SNR leading coefficients. -/
theorem xpHarq_two_round_rate_configs :
    (0 < (2 : ℝ) ^ ((2 : ℝ) + 1) * 2 * Real.log 2 - ((2 : ℝ) ^ (2 : ℝ) - 1) ∧
      diversityOrder
        (fun γbar ↦ outageProb (canonicalRayleighMeasure 2 (fun _ ↦ 1) 1) ![2, 1]
          (fun k (ω : Fin 2 → ℝ) ↦ γbar * ω k)) = 2) ∧
    (0 < (2 : ℝ) ^ ((2 : ℝ) + 3) * 2 * Real.log 2 - ((2 : ℝ) ^ (2 : ℝ) - 1) ∧
      diversityOrder
        (fun γbar ↦ outageProb (canonicalRayleighMeasure 2 (fun _ ↦ 1) 1) ![2, 3]
          (fun k (ω : Fin 2 → ℝ) ↦ γbar * ω k)) = 2) ∧
    (0 < (2 : ℝ) ^ ((2 : ℝ) + 5) * 2 * Real.log 2 - ((2 : ℝ) ^ (2 : ℝ) - 1) ∧
      diversityOrder
        (fun γbar ↦ outageProb (canonicalRayleighMeasure 2 (fun _ ↦ 1) 1) ![2, 5]
          (fun k (ω : Fin 2 → ℝ) ↦ γbar * ω k)) = 2) :=
  ⟨⟨two_rpow_mul_log_sub_pos (by norm_num) (by norm_num),
      diversityOrder_outageProb_two_canonical (by norm_num) (by norm_num)⟩,
   ⟨two_rpow_mul_log_sub_pos (by norm_num) (by norm_num),
      diversityOrder_outageProb_two_canonical (by norm_num) (by norm_num)⟩,
   ⟨two_rpow_mul_log_sub_pos (by norm_num) (by norm_num),
      diversityOrder_outageProb_two_canonical (by norm_num) (by norm_num)⟩⟩

/-- Intended-domain verification of the three-round XP-HARQ bounds, generalized Fox's `H` upper
bound, recursive high-SNR constant `hbar R 1 1`, and diversity order `3` on
`canonicalRayleighMeasure 3 P σsq`. -/
theorem xpHarq_three_round_benchmark {P : Fin 3 → ℝ} (hP : ∀ k, 0 < P k)
    {σsq : ℝ} (hσ : 0 < σsq) {R : Fin 3 → ℝ} (hR : ∀ k, 0 < R k) {c : ℝ} (hc : 0 < c) :
    let ℙ := canonicalRayleighMeasure 3 P σsq
    let γ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun k ω ↦ ω k
    outageProbLowerBound P σsq R ≤ outageProb ℙ R γ ∧
    outageProb ℙ R γ ≤ outageProbUpperBound ℙ R γ ∧
    (outageProbUpperBound ℙ R γ : ℂ) =
      Complex.generalizedFoxHY 1 3
        (Fin.snoc (fun k : Fin 3 ↦ ((0 : ℂ), (1 : ℝ), σsq / P k, (1 : ℂ)))
          ((1 : ℂ), (1 : ℝ), (0 : ℝ), (1 : ℂ)))
        (fun _ : Fin 1 ↦ ((0 : ℂ), (1 : ℝ), (0 : ℝ), (1 : ℂ)))
        c (((∏ k : Fin 3, P k / σsq) / (2 : ℝ) ^ accumRate R 3 : ℝ) : ℂ) ∧
    0 < hbar R 1 1 ∧
    diversityOrder
      (fun γbar ↦ outageProb (canonicalRayleighMeasure 3 (fun _ ↦ 1) 1) R
        (fun k (ω : Fin 3 → ℝ) ↦ γbar * ω k)) = 3 := by
  intro ℙ γ
  have _ : IsProbabilityMeasure ℙ := isProbabilityMeasure_canonicalRayleighMeasure hP hσ
  have hind : ProbabilityTheory.iIndepFun γ ℙ := iIndepFun_canonicalRayleighMeasure hP hσ
  have hlaw : ∀ k, ProbabilityTheory.HasLaw (γ k) (ProbabilityTheory.expMeasure (σsq / P k)) ℙ :=
    hasLaw_canonicalRayleighMeasure hP hσ
  exact ⟨outageProb_ge_lowerBound hind hP hσ hlaw (fun k ↦ (hR k).le),
    outageProb_le_upperBound (by omega),
    outageProbUpperBound_eq_foxHY (by omega) hind hP hσ hlaw hR hc,
    hbar_three_one_one_pos hR,
    by simpa using diversityOrder_outageProb_canonical (K := 3) (by omega) hR⟩

/-- Concrete Section IV three-round rate configurations `R = (2, 1, 0.5)` and `R = (2, 3, 0.5)`
achieving positive high-SNR leading coefficients and diversity order `3`. -/
theorem xpHarq_three_round_rate_configs :
    (0 < hbar ![2, 1, 1 / 2] 1 1 ∧
      diversityOrder
        (fun γbar ↦ outageProb (canonicalRayleighMeasure 3 (fun _ ↦ 1) 1) ![2, 1, 1 / 2]
          (fun k (ω : Fin 3 → ℝ) ↦ γbar * ω k)) = 3) ∧
    (0 < hbar ![2, 3, 1 / 2] 1 1 ∧
      diversityOrder
        (fun γbar ↦ outageProb (canonicalRayleighMeasure 3 (fun _ ↦ 1) 1) ![2, 3, 1 / 2]
          (fun k (ω : Fin 3 → ℝ) ↦ γbar * ω k)) = 3) := by
  have hR₁ : ∀ k : Fin 3, 0 < (![2, 1, 1 / 2] : Fin 3 → ℝ) k := fun k ↦ by
    fin_cases k <;> norm_num
  have hR₂ : ∀ k : Fin 3, 0 < (![2, 3, 1 / 2] : Fin 3 → ℝ) k := fun k ↦ by
    fin_cases k <;> norm_num
  exact ⟨⟨hbar_three_one_one_pos hR₁,
      by simpa using diversityOrder_outageProb_canonical (K := 3) (by omega) hR₁⟩,
    ⟨hbar_three_one_one_pos hR₂,
      by simpa using diversityOrder_outageProb_canonical (K := 3) (by omega) hR₂⟩⟩

end ClosedFormAndBenchmarks

end

end Papers.arxiv_2209_12785
