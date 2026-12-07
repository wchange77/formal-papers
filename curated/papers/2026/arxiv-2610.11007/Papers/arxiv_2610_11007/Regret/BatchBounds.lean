module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexuan Liu, Yuning Yang, Tiancheng Zhao,
   "Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored
   Feedback", arXiv:2610.11007 (v1), https://arxiv.org/abs/2610.11007. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Probability.Moments.SubGaussian
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_2610_11007.Regret.ExploreMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Batch Concentration, Estimation Error Bounds, and Plug-In Stability for ETC-$m$

Formalizes the multiplicative Chernoff and Hoeffding probability bound
$\Pr(\mathcal{G}_0^c) \le 5 / (6 T)$, the deterministic batch/item estimation error bounds
($\epsilon_A$, $\epsilon_a$, $\epsilon_\beta$), and the plug-in net-value stability inequality
$|\hat R(S) - R(S)| \le |S| \varepsilon_{\mathrm{SD}}(n_0)$ from Appendix C.5 of Zexuan Liu,
Yuning Yang, and Tiancheng Zhao, *Curating Always-Loaded Context for LLM Agents: A Capacitated
Assortment Model with Censored Feedback* (`arXiv:2610.11007v1`), under standard Lean axioms.

## Main declarations

- `exploreObsMeasure_relevantCount_lt_le`, `exploreObsMeasure_empCompliance_bad_le`,
  `exploreObsMeasure_empGainBar_bad_le`, `exploreObsMeasure_compl_goodBatchEvent_le`:
  high-probability concentration guarantees for (G1), (G2), (G3), and union bound
  $\Pr(\mathcal{G}_0^c) \le 5 / (6 T)$.
- `abs_estBatchLoad_sub_le`, `abs_estItemLoad_sub_le`, `abs_estBeta_sub_le`, `batch_error_bounds`:
  Lemma C.10 (`lem:batch`) estimation guarantees for $\hat A_j$, $\hat a_i$, and $\hat\beta_i$.
- `abs_estNetValue_sub_le`: Lemma C.11 (`lem:plugin`) plug-in stability bound
  $|\hat R(S) - R(S)| \le |S| \varepsilon_{\mathrm{SD}}(n_0)$ for $|S| \le n_B$.

## Source correspondence

- Batch error probability, load, and item estimation bounds: Appendix C.5 (`\label{app:regret}`,
  Lemma C.10 `\label{lem:batch}`).
- Plug-in stability inequality: Appendix C.5 (`\label{app:regret}`, Lemma C.11
  `\label{lem:plugin}`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2610_11007

/-! ### Concentration Bounds for (G1), (G2), and (G3) -/

private lemma eight_mul_log_div_pMin_gt_one {N T : ℕ} {pMin : ℝ} (hN : 1 ≤ N) (hT : 1 ≤ T)
    (hpPos : 0 < pMin) (hpLe : pMin ≤ 1) :
    1 < 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / pMin := by
  have h6NT : (6 : ℝ) ≤ 6 * (N : ℝ) * (T : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    nlinarith
  have hBnd := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 1) one_pos
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one, abs_one, Nat.factorial_one, one_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
    Nat.cast_ofNat] at hBnd
  have hExpLt6 : Real.exp 1 < 6 := by linarith [(abs_le.mp hBnd).2]
  have hLogGt1 : 1 < Real.log (6 * (N : ℝ) * (T : ℝ)) := by
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hExpLt6 h6NT)
    rwa [Real.log_exp] at this
  have hNum : 8 < 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) := by linarith
  have hDiv : 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) ≤
      8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / pMin :=
    le_div_self (by linarith) hpPos hpLe
  linarith

private lemma six_mul_nat_gt_one {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) :
    1 < 6 * (N : ℝ) * (T : ℝ) := by
  have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  nlinarith

private lemma log_six_mul_pos {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) :
    0 < Real.log (6 * (N : ℝ) * (T : ℝ)) :=
  Real.log_pos (six_mul_nat_gt_one hN hT)

private lemma one_le_n0_of_hn0 {ϖ : FeedbackChannel} {laws : GainLaws ϖ}
    (hMag : MagnitudeCondition ϖ laws) {N T n0 : ℕ}
    (hN : 1 ≤ N) (hT : 1 ≤ T) (i : ℕ)
    (hn0 : 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / hMag.pMin ≤ (n0 : ℝ)) :
    hMag.pMin ≤ 1 ∧ 1 ≤ n0 := by
  have hpMinLe1 : hMag.pMin ≤ 1 := (hMag.pMin_le i).trans (ϖ.relevanceProb_le_one i)
  refine ⟨hpMinLe1, ?_⟩
  have hGt := lt_of_lt_of_le (eight_mul_log_div_pMin_gt_one hN hT hMag.pMin_pos hpMinLe1) hn0
  have : (1 : ℝ) < (n0 : ℝ) := hGt
  exact_mod_cast this.le

private lemma cellMeasure_tail_prob (ϖ : FeedbackChannel) (laws : GainLaws ϖ) (S : Finset ℕ)
    (i : ℕ) :
    IsProbabilityMeasure
      ((bernoulliMeasure true false
          ⟨ϖ.compliance S i, ϖ.compliance_nonneg S i, ϖ.compliance_le_one S i⟩).prod
        ((condGainMeasure
            ⟨ϖ.harmProb i, ϖ.harmProb_nonneg i, ϖ.harmProb_le_one i⟩
            (laws.posLaw i) (laws.negLaw i)).prod
          ((bernoulliMeasure true false
              ⟨ϖ.harmFlagRate, ϖ.harmFlagRate_pos.le, ϖ.harmFlagRate_le_one⟩).prod
            (bernoulliMeasure true false
              ⟨ϖ.gapRate i, (ϖ.gapRate_pos i).le, ϖ.gapRate_le_one i⟩)))) := by
  have := laws.posLaw_prob i
  have := laws.negLaw_prob i
  infer_instance

private abbrev batchObsSlice (N s n0 L j i : ℕ)
    (obsSeq : Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ))
    (k : Fin (exploreSessionsPerBatch n0 L)) : ObsSymbol × (Unit ⊕ ℝ) :=
  empSessionObs N s n0 L j obsSeq k i

private abbrev batchLatSlice (n : ℕ) (x : Fin n → LatentDraw) (k : Fin n) :
    ObsSymbol × (Unit ⊕ ℝ) :=
  magObserveCell true (x k)

private lemma exploreObsMeasure_real_preimage_eq (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    {N s n0 L i : ℕ} (hs : 1 ≤ s) (hi : i ∈ pool N)
    {obsSet : Set (Fin (exploreSessionsPerBatch n0 L) → ObsSymbol × (Unit ⊕ ℝ))}
    (hmObsSet : MeasurableSet obsSet) :
    (exploreObsMeasure ϖ laws N s n0 L).real
        (batchObsSlice N s n0 L (batchOf s i) i ⁻¹' obsSet) =
      (latentBatchMeasure ϖ laws (etcBatch N s (batchOf s i)) i
        (exploreSessionsPerBatch n0 L)).real
        (batchLatSlice (exploreSessionsPerBatch n0 L) ⁻¹' obsSet) := by
  have hmExtract : Measurable (batchObsSlice N s n0 L (batchOf s i) i) :=
    measurable_pi_iff.mpr fun k ↦ measurable_empSessionObs N s n0 L (batchOf s i) k i
  have hmLat : Measurable (batchLatSlice (exploreSessionsPerBatch n0 L)) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_magObserveCell true).comp (measurable_pi_apply k)
  rw [measureReal_def, measureReal_def,
    ← Measure.map_apply hmExtract hmObsSet,
    ← Measure.map_apply hmLat hmObsSet,
    exploreObsMeasure_map_latent_eq ϖ laws hs hi]

/-- Failure probability bound for (G1):
$\Pr(N_i < n p_i / 2) \le 1 / (6 N T)$ under magnitude feedback and
$n_0 \ge 8 \ln(6 N T) / p_{\min}$. -/
theorem exploreObsMeasure_relevantCount_lt_le (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (hMag : MagnitudeCondition ϖ laws) {N s T n0 L i : ℕ}
    (hN : 1 ≤ N) (hT : 1 ≤ T) (hL : 1 ≤ L) (hs : 1 ≤ s) (hi : i ∈ pool N)
    (hn0 : 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / hMag.pMin ≤ (n0 : ℝ)) :
    (exploreObsMeasure ϖ laws N s n0 L).real
        {obsSeq | (empRelevantCount N s n0 L obsSeq i : ℝ) <
          (exploreSessionsPerBatch n0 L : ℝ) * ϖ.relevanceProb i / 2} ≤
      1 / (6 * (N : ℝ) * (T : ℝ)) := by
  let j := batchOf s i
  let n := exploreSessionsPerBatch n0 L
  let S := etcBatch N s j
  let pI : unitInterval := ⟨ϖ.relevanceProb i, ϖ.relevanceProb_nonneg i, ϖ.relevanceProb_le_one i⟩
  obtain ⟨hpMinLe1, hn0Pos⟩ := one_le_n0_of_hn0 hMag hN hT i hn0
  have hnLe : n0 ≤ n := le_exploreSessionsPerBatch n0 hL
  let obsSet : Set (Fin n → ObsSymbol × (Unit ⊕ ℝ)) :=
    {y | ((∑ k : Fin n, if obsRelevant (y k) then 1 else 0 : ℕ) : ℝ) <
      (n : ℝ) * ϖ.relevanceProb i / 2}
  have hmObsSet : MeasurableSet obsSet := by
    have hmSumNat : Measurable fun y : Fin n → ObsSymbol × (Unit ⊕ ℝ) ↦
        ∑ k : Fin n, if obsRelevant (y k) then (1 : ℕ) else 0 :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_of_countable fun b : Bool ↦ if b then (1 : ℕ) else 0).comp
          (measurable_obsRelevant.comp (measurable_pi_apply k))
    exact measurableSet_lt
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hmSumNat) measurable_const
  have hEvent : {obsSeq | (empRelevantCount N s n0 L obsSeq i : ℝ) <
      (n : ℝ) * ϖ.relevanceProb i / 2} = batchObsSlice N s n0 L j i ⁻¹' obsSet := by
    ext obsSeq
    dsimp only [obsSet, batchObsSlice, j, n]
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, empRelevantCount_def]
  let sumRel : (Fin n → LatentDraw) → ℕ :=
    fun x ↦ ∑ k : Fin n, if (x k).relevant then 1 else 0
  have hPreLat : batchLatSlice n ⁻¹' obsSet =
      {x | (sumRel x : ℝ) < (n : ℝ) * ϖ.relevanceProb i / 2} := by
    ext x
    dsimp only [obsSet, batchLatSlice, sumRel]
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    simp only [obsRelevant_magObserveCell_true]
  have hLatSub : {x : Fin n → LatentDraw | (sumRel x : ℝ) < (n : ℝ) * ϖ.relevanceProb i / 2} ⊆
      {x : Fin n → LatentDraw | (sumRel x : ℝ) ≤ (1 - 1 / 2) * ((pI : ℝ) * (n : ℝ))} := by
    intro x hx; rw [Set.mem_ofPred_eq] at hx ⊢; linarith
  have hmBin : Measurable fun (x : Fin n → LatentDraw) (k : Fin n) ↦
      if (x k).relevant then (1 : ℕ) else 0 :=
    measurable_pi_iff.mpr fun k ↦
      ((measurable_of_countable fun b : Bool ↦ if b then (1 : ℕ) else 0).comp measurable_fst).comp
        (measurable_pi_apply k)
  have hLatEq :
      (latentBatchMeasure ϖ laws S i n).map (fun x (k : Fin n) ↦ if (x k).relevant then 1 else 0) =
        Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, pI) := by
    symm
    refine Measure.pi_eq fun E _ ↦ ?_
    have hPreE : (fun (x : Fin n → LatentDraw) (k : Fin n) ↦
          if (x k).relevant then (1 : ℕ) else 0) ⁻¹' Set.univ.pi E =
        Set.univ.pi fun k : Fin n ↦ (fun x : LatentDraw ↦ if x.relevant then 1 else 0) ⁻¹' E k := by
      ext x; simp
    rw [Measure.map_apply hmBin (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete),
      hPreE, latentBatchMeasure_def, Measure.pi_pi]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hCoord : (cellMeasure ϖ laws S i).map (fun x : LatentDraw ↦
        if x.relevant then (1 : ℕ) else 0) = Ber((1 : ℕ), 0, pI) := by
      have hm1 : Measurable (fun b : Bool ↦ if b then (1 : ℕ) else 0) := measurable_of_countable _
      have hm2 : Measurable (fun x : LatentDraw ↦ x.relevant) := measurable_fst
      have hComp : (fun x : LatentDraw ↦ if x.relevant then (1 : ℕ) else 0) =
          (fun b : Bool ↦ if b then (1 : ℕ) else 0) ∘ (fun x : LatentDraw ↦ x.relevant) := rfl
      have hTailProb := cellMeasure_tail_prob ϖ laws S i
      have hFst : (cellMeasure ϖ laws S i).map (fun x : LatentDraw ↦ x.relevant) =
          bernoulliMeasure true false pI := by
        rw [cellMeasure_def]
        exact Measure.fst_prod
      rw [hComp, ← Measure.map_map hm1 hm2, hFst, map_bernoulliMeasure]
      rfl
    have hmCellRel : Measurable (fun x : LatentDraw ↦ if x.relevant then (1 : ℕ) else 0) :=
      (measurable_of_countable fun b : Bool ↦ if b then (1 : ℕ) else 0).comp measurable_fst
    rw [← hCoord, Measure.map_apply hmCellRel MeasurableSet.of_discrete]
  have hHasLaw : HasLaw sumRel Bin(n, pI) (latentBatchMeasure ϖ laws S i n) := by
    have hPi := hasLaw_sum_pi_bernoulliMeasure (Fin n) pI
    have hNatMap : HasLaw (fun b : Fin n → ℕ ↦ ∑ k : Fin n, b k) Bin(n, pI)
        ((latentBatchMeasure ϖ laws S i n).map
          (fun x (k : Fin n) ↦ if (x k).relevant then (1 : ℕ) else 0)) := by
      rw [hLatEq]; simpa [Fintype.card_fin] using hPi
    exact hNatMap.comp ⟨hmBin.aemeasurable, rfl⟩
  have hChern := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hHasLaw
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hMapReal := exploreObsMeasure_real_preimage_eq ϖ laws hs hi hmObsSet
  rw [hEvent, hMapReal, hPreLat]
  refine (measureReal_mono hLatSub).trans (hChern.trans ?_)
  have hExpLe : -((pI : ℝ) * (n : ℝ)) * (1 / 2 : ℝ) ^ 2 / 2 ≤
      -Real.log (6 * (N : ℝ) * (T : ℝ)) := by
    have hnR : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnLe
    have hProdGe : 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) ≤ (pI : ℝ) * (n : ℝ) := by
      calc
        8 * Real.log (6 * (N : ℝ) * (T : ℝ))
            = hMag.pMin * (8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / hMag.pMin) := by
              field_simp [hMag.pMin_pos.ne']
        _ ≤ (pI : ℝ) * (n : ℝ) := by
            exact mul_le_mul (hMag.pMin_le i) (hn0.trans hnR)
              (div_nonneg (by positivity [log_six_mul_pos hN hT]) hMag.pMin_pos.le)
              (ϖ.relevanceProb_nonneg i)
    linarith
  calc
    Real.exp (-((pI : ℝ) * (n : ℝ)) * (1 / 2 : ℝ) ^ 2 / 2)
        ≤ Real.exp (-Real.log (6 * (N : ℝ) * (T : ℝ))) := Real.exp_le_exp.mpr hExpLe
    _ = 1 / (6 * (N : ℝ) * (T : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity [six_mul_nat_gt_one hN hT]), one_div]

private lemma bernoulli_mean_indicator_bool (qI : unitInterval) {n : ℕ} (k : Fin n) :
    ∫ bs : Fin n → Bool, (if bs k then (1 : ℝ) else 0)
      ∂(Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false qI) = (qI : ℝ) := by
  let μPi := Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false qI
  let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hEval : μPi.map (fun bs : Fin n → Bool ↦ bs k) = bernoulliMeasure true false qI :=
    (measurePreserving_eval (fun _ : Fin n ↦ bernoulliMeasure true false qI) k).map_eq
  have hf : Measurable ind := measurable_of_countable _
  have hInt : ∫ bs : Fin n → Bool, ind (bs k) ∂μPi =
      ∫ b : Bool, ind b ∂(μPi.map (fun bs : Fin n → Bool ↦ bs k)) :=
    (integral_map (measurable_pi_apply k).aemeasurable hf.aestronglyMeasurable).symm
  change ∫ bs : Fin n → Bool, ind (bs k) ∂μPi = (qI : ℝ)
  rw [hInt, hEval, integral_bernoulliMeasure]
  simp [ind]

private lemma bernoulli_subset_hoeffding (qI : unitInterval) (upper : Bool) {n : ℕ}
    (s : Finset (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) :
    let g : Bool → ℝ := fun b ↦
      if upper then (if b then (1 : ℝ) else 0) - (qI : ℝ)
      else (qI : ℝ) - (if b then (1 : ℝ) else 0)
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false qI).real
        {bs : Fin n → Bool | (s.card : ℝ) * ε ≤ ∑ k ∈ s, g (bs k)} ≤
      Real.exp (-2 * (s.card : ℝ) * ε ^ 2) := by
  intro g
  let μPi := Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false qI
  rcases Nat.eq_zero_or_pos s.card with hs0 | hsPos
  · have hEmpty : s = ∅ := Finset.card_eq_zero.mp hs0
    subst hEmpty
    simp only [Finset.card_empty, CharP.cast_eq_zero, mul_zero, zero_mul, Real.exp_zero]
    exact measureReal_le_one (μ := μPi)
  have hsPosR : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hsPos
  let Y : Fin n → (Fin n → Bool) → ℝ := fun k bs ↦ g (bs k)
  have hIndep : iIndepFun Y μPi := by
    change iIndepFun (fun k (bs : Fin n → Bool) ↦ g (bs k)) (Measure.pi _)
    rw [← Measure.infinitePi_eq_pi]
    exact iIndepFun_infinitePi (X := fun (_ : Fin n) (b : Bool) ↦ g b)
      fun _ ↦ measurable_of_countable _
  have hQuarter : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by ext; norm_num
  have hSubG : ∀ k ∈ s, HasSubgaussianMGF (Y k) (1 / 4) μPi := by
    intro k _
    have hm : AEMeasurable (fun bs : Fin n → Bool ↦ if bs k then (1 : ℝ) else 0) μPi :=
      (measurable_of_countable (fun bs : Fin n → Bool ↦ if bs k then (1 : ℝ) else 0)).aemeasurable
    have hb : ∀ᵐ bs ∂μPi, (if bs k then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 :=
      Filter.Eventually.of_forall fun bs ↦ by split_ifs <;> norm_num
    have hRaw := hasSubgaussianMGF_of_mem_Icc hm hb
    rw [bernoulli_mean_indicator_bool qI k, hQuarter] at hRaw
    cases upper
    · exact hRaw.neg.congr (Filter.Eventually.of_forall fun bs ↦ by simp [Y, g])
    · exact hRaw.congr (Filter.Eventually.of_forall fun bs ↦ by simp [Y, g])
  have hHoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndep hSubG
    (mul_nonneg hsPosR.le hε)
  simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat] at hHoeff
  refine hHoeff.trans_eq ?_
  field_simp [hsPosR.ne']
  ring

/-- Failure probability bound for (G2):
$\Pr(N_i \ge n p_i / 2 \;\land\;
  |\hat q_i - q_i(\mathcal{J}_{j(i)})| > \epsilon_0) \le 1 / (3 N T)$. -/
theorem exploreObsMeasure_empCompliance_bad_le (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (hMag : MagnitudeCondition ϖ laws) {N s T n0 L i : ℕ}
    (hN : 1 ≤ N) (hT : 1 ≤ T) (hL : 1 ≤ L) (hs : 1 ≤ s) (hi : i ∈ pool N)
    (hn0 : 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / hMag.pMin ≤ (n0 : ℝ)) :
    (exploreObsMeasure ϖ laws N s n0 L).real
        {obsSeq |
          (exploreSessionsPerBatch n0 L : ℝ) * ϖ.relevanceProb i / 2 ≤
            (empRelevantCount N s n0 L obsSeq i : ℝ) ∧
          epsZero N T n0 hMag.pMin <
            |empCompliance N s n0 L obsSeq i - ϖ.compliance (etcBatch N s (batchOf s i)) i|} ≤
      1 / (3 * (N : ℝ) * (T : ℝ)) := by
  let j := batchOf s i
  let n := exploreSessionsPerBatch n0 L
  let S := etcBatch N s j
  let pI : unitInterval := ⟨ϖ.relevanceProb i, ϖ.relevanceProb_nonneg i, ϖ.relevanceProb_le_one i⟩
  let qI : unitInterval := ⟨ϖ.compliance S i, ϖ.compliance_nonneg S i, ϖ.compliance_le_one S i⟩
  let eps0 := epsZero N T n0 hMag.pMin
  obtain ⟨hpMinLe1, hn0Pos⟩ := one_le_n0_of_hn0 hMag hN hT i hn0
  have hnPos : 1 ≤ n := hn0Pos.trans (le_exploreSessionsPerBatch n0 hL)
  have heps0Nonneg : 0 ≤ eps0 := epsZero_nonneg N T n0 hMag.pMin
  let relCnt : (Fin n → ObsSymbol × (Unit ⊕ ℝ)) → ℕ :=
    fun y ↦ ∑ k : Fin n, if obsRelevant (y k) then 1 else 0
  let empQ : (Fin n → ObsSymbol × (Unit ⊕ ℝ)) → ℝ := fun y ↦
    if relCnt y = 0 then 0
    else (∑ k : Fin n, if obsRelevant (y k) && obsComplied (y k) then (1 : ℝ) else 0) /
      (relCnt y : ℝ)
  let obsSet : Set (Fin n → ObsSymbol × (Unit ⊕ ℝ)) :=
    {y | (n : ℝ) * ϖ.relevanceProb i / 2 ≤ (relCnt y : ℝ) ∧ eps0 < |empQ y - ϖ.compliance S i|}
  have hmRelCnt : Measurable relCnt :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_of_countable fun b : Bool ↦ if b then (1 : ℕ) else 0).comp
        (measurable_obsRelevant.comp (measurable_pi_apply k))
  have hmRelCntR : Measurable fun y : Fin n → ObsSymbol × (Unit ⊕ ℝ) ↦ (relCnt y : ℝ) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hmRelCnt
  have hmEmpQ : Measurable empQ := by
    have hmNum : Measurable fun y : Fin n → ObsSymbol × (Unit ⊕ ℝ) ↦
        ∑ k : Fin n, if obsRelevant (y k) && obsComplied (y k) then (1 : ℝ) else 0 :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        ((measurable_of_countable fun b : Bool × Bool ↦ if b.1 && b.2 then (1 : ℝ) else 0).comp
          ((measurable_obsRelevant.prodMk measurable_obsComplied).comp (measurable_pi_apply k)))
    exact Measurable.ite ((measurableSet_singleton 0).preimage hmRelCnt) measurable_const
      (hmNum.div hmRelCntR)
  have hmObsSet : MeasurableSet obsSet :=
    (measurableSet_le measurable_const hmRelCntR).inter
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hmEmpQ.sub_const _)))
  have hEvent : {obsSeq |
      (n : ℝ) * ϖ.relevanceProb i / 2 ≤ (empRelevantCount N s n0 L obsSeq i : ℝ) ∧
      eps0 < |empCompliance N s n0 L obsSeq i - ϖ.compliance S i|} =
      batchObsSlice N s n0 L j i ⁻¹' obsSet := by
    ext obsSeq
    dsimp only [obsSet, batchObsSlice, relCnt, empQ, j, S]
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    simp_rw [empCompliance_def, empRelevantCount_def]
    rfl
  let pairMap : (Fin n → LatentDraw) → ((Fin n → Bool) × (Fin n → Bool)) :=
    fun x ↦ (fun k ↦ (x k).relevant, fun k ↦ (x k).complied)
  let relCntRC : (Fin n → Bool) → ℕ := fun r ↦ ∑ k : Fin n, if r k then 1 else 0
  let empQRC : (Fin n → Bool) × (Fin n → Bool) → ℝ := fun p ↦
    if relCntRC p.1 = 0 then 0
    else (∑ k : Fin n, if p.1 k && p.2 k then (1 : ℝ) else 0) / (relCntRC p.1 : ℝ)
  let pairSet : Set ((Fin n → Bool) × (Fin n → Bool)) :=
    {p | (n : ℝ) * ϖ.relevanceProb i / 2 ≤ (relCntRC p.1 : ℝ) ∧
      eps0 < |empQRC p - ϖ.compliance S i|}
  have hmPairSet : MeasurableSet pairSet := MeasurableSet.of_discrete
  have hPreLat : batchLatSlice n ⁻¹' obsSet = pairMap ⁻¹' pairSet := by
    ext x
    dsimp only [obsSet, pairSet, batchLatSlice, pairMap, relCnt, empQ, relCntRC, empQRC]
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    simp only [obsRelevant_magObserveCell_true, obsComplied_magObserveCell_true]
    have hBool : ∀ k : Fin n, ((x k).relevant && ((x k).relevant && (x k).complied)) =
        ((x k).relevant && (x k).complied) := fun k ↦ by
      cases (x k).relevant <;> simp
    simp only [hBool]
  let μRel := Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false pI
  let μComp := Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false qI
  have hmPairMap : Measurable pairMap :=
    (measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)).prodMk
      (measurable_pi_iff.mpr fun k ↦ (measurable_fst.comp measurable_snd).comp
        (measurable_pi_apply k))
  have hPairReal :
      (exploreObsMeasure ϖ laws N s n0 L).real (batchObsSlice N s n0 L j i ⁻¹' obsSet) =
        (μRel.prod μComp).real pairSet := by
    rw [exploreObsMeasure_real_preimage_eq ϖ laws hs hi hmObsSet, hPreLat,
      measureReal_def, measureReal_def,
      ← Measure.map_apply hmPairMap hmPairSet,
      latentBatchMeasure_map_rel_comp ϖ laws S i n]
  rw [hEvent, hPairReal]
  have hFiberLe : ∀ r : Fin n → Bool,
      μComp (Prod.mk r ⁻¹' pairSet) ≤ ENNReal.ofReal (1 / (3 * (N : ℝ) * (T : ℝ))) := by
    intro r
    by_cases hr : (n : ℝ) * ϖ.relevanceProb i / 2 ≤ (relCntRC r : ℝ)
    · let sr : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ r k = true
      have hCardSr : sr.card = relCntRC r := by
        simp only [sr, relCntRC, Finset.card_filter]
      have hpPos : 0 < ϖ.relevanceProb i := lt_of_lt_of_le hMag.pMin_pos (hMag.pMin_le i)
      have hnPosR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnPos
      have hSrPosR : 0 < (sr.card : ℝ) := by
        have hHalfPos : 0 < (n : ℝ) * ϖ.relevanceProb i / 2 := by positivity
        rw [hCardSr]; linarith
      have hSrNe0 : relCntRC r ≠ 0 := by
        rw [← hCardSr]; intro h0; rw [h0] at hSrPosR; norm_num at hSrPosR
      have hSub : Prod.mk r ⁻¹' pairSet ⊆
          {c : Fin n → Bool | (sr.card : ℝ) * eps0 ≤
              ∑ k ∈ sr, ((if c k then (1 : ℝ) else 0) - (qI : ℝ))} ∪
          {c : Fin n → Bool | (sr.card : ℝ) * eps0 ≤
              ∑ k ∈ sr, ((qI : ℝ) - (if c k then (1 : ℝ) else 0))} := by
        intro c hc
        rw [Set.mem_preimage, Set.mem_ofPred_eq] at hc
        have hSumEq :
            ∑ k : Fin n, (if r k && c k then (1 : ℝ) else 0) =
              ∑ k ∈ sr, if c k then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ r k = true)]
          have hZero :
              ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ r k = true),
                  (if r k && c k then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hrF : r k = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hk).2
            simp [hrF]
          rw [hZero, add_zero]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hrT : r k = true := (Finset.mem_filter.mp hk).2
          simp [hrT]
        have hEmpEq : empQRC (r, c) = (∑ k ∈ sr, if c k then (1 : ℝ) else 0) / (sr.card : ℝ) := by
          dsimp only [empQRC]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hSrNe0, hSumEq, ← hCardSr]
        have hAbsGt : eps0 <
            |((∑ k ∈ sr, if c k then (1 : ℝ) else 0) - (sr.card : ℝ) * (qI : ℝ)) /
              (sr.card : ℝ)| := by
          have hDiff :
              empQRC (r, c) - ϖ.compliance S i =
                ((∑ k ∈ sr, if c k then (1 : ℝ) else 0) - (sr.card : ℝ) * (qI : ℝ)) /
                  (sr.card : ℝ) := by
            rw [hEmpEq, sub_div, mul_div_cancel_left₀ _ hSrPosR.ne']
          rw [← hDiff]; exact hc.2
        have hMulGt : (sr.card : ℝ) * eps0 <
            |(∑ k ∈ sr, if c k then (1 : ℝ) else 0) - (sr.card : ℝ) * (qI : ℝ)| := by
          rw [abs_div, abs_of_pos hSrPosR, lt_div_iff₀ hSrPosR, mul_comm] at hAbsGt
          exact hAbsGt
        have hRew1 : (∑ k ∈ sr, ((if c k then (1 : ℝ) else 0) - (qI : ℝ))) =
            (∑ k ∈ sr, if c k then (1 : ℝ) else 0) - (sr.card : ℝ) * (qI : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hRew2 : (∑ k ∈ sr, ((qI : ℝ) - (if c k then (1 : ℝ) else 0))) =
            (sr.card : ℝ) * (qI : ℝ) - (∑ k ∈ sr, if c k then (1 : ℝ) else 0) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        simp only [Set.mem_union, Set.mem_ofPred_eq, hRew1, hRew2]
        rcases le_total 0 ((∑ k ∈ sr, if c k then (1 : ℝ) else 0) - (sr.card : ℝ) * (qI : ℝ)) with
          hNonneg | hNeg
        · exact Or.inl (by rw [abs_of_nonneg hNonneg] at hMulGt; exact hMulGt.le)
        · exact Or.inr (by rw [abs_of_nonpos hNeg] at hMulGt; linarith)
      have hUp := bernoulli_subset_hoeffding qI true sr heps0Nonneg
      have hDn := bernoulli_subset_hoeffding qI false sr heps0Nonneg
      have hRealLe : μComp.real (Prod.mk r ⁻¹' pairSet) ≤ 1 / (3 * (N : ℝ) * (T : ℝ)) := by
        have hUnion : μComp.real (Prod.mk r ⁻¹' pairSet) ≤
            2 * Real.exp (-2 * (sr.card : ℝ) * eps0 ^ 2) := by
          calc
            μComp.real (Prod.mk r ⁻¹' pairSet)
                ≤ μComp.real ({c : Fin n → Bool | (sr.card : ℝ) * eps0 ≤
                      ∑ k ∈ sr, ((if c k then (1 : ℝ) else 0) - (qI : ℝ))} ∪
                    {c : Fin n → Bool | (sr.card : ℝ) * eps0 ≤
                      ∑ k ∈ sr, ((qI : ℝ) - (if c k then (1 : ℝ) else 0))}) :=
                  measureReal_mono hSub (measure_ne_top _ _)
            _ ≤ μComp.real {c : Fin n → Bool | (sr.card : ℝ) * eps0 ≤
                    ∑ k ∈ sr, ((if c k then (1 : ℝ) else 0) - (qI : ℝ))} +
                  μComp.real {c : Fin n → Bool | (sr.card : ℝ) * eps0 ≤
                    ∑ k ∈ sr, ((qI : ℝ) - (if c k then (1 : ℝ) else 0))} :=
                measureReal_union_le _ _
            _ ≤ Real.exp (-2 * (sr.card : ℝ) * eps0 ^ 2) +
                  Real.exp (-2 * (sr.card : ℝ) * eps0 ^ 2) := add_le_add hUp hDn
            _ = 2 * Real.exp (-2 * (sr.card : ℝ) * eps0 ^ 2) := by ring
        have hExpGe : Real.log (6 * (N : ℝ) * (T : ℝ)) ≤ 2 * (sr.card : ℝ) * eps0 ^ 2 := by
          have hnR : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_exploreSessionsPerBatch n0 hL
          have hLogNonneg : 0 ≤ Real.log (6 * (N : ℝ) * (T : ℝ)) := (log_six_mul_pos hN hT).le
          have hn0PosR : 0 < (n0 : ℝ) := by exact_mod_cast hn0Pos
          have hepsSq : eps0 ^ 2 = Real.log (6 * (N : ℝ) * (T : ℝ)) / ((n0 : ℝ) * hMag.pMin) := by
            dsimp [eps0]
            rw [epsZero_def,
              Real.sq_sqrt (div_nonneg hLogNonneg (mul_nonneg hn0PosR.le hMag.pMin_pos.le))]
          have h2Sr : (n0 : ℝ) * hMag.pMin ≤ 2 * (sr.card : ℝ) := by
            have h1 : (n0 : ℝ) * hMag.pMin ≤ (n : ℝ) * ϖ.relevanceProb i :=
              mul_le_mul hnR (hMag.pMin_le i) hMag.pMin_pos.le hnPosR.le
            have h2 : (n : ℝ) * ϖ.relevanceProb i / 2 ≤ (sr.card : ℝ) := by rwa [hCardSr]
            linarith
          have hProd : (n0 : ℝ) * hMag.pMin * eps0 ^ 2 = Real.log (6 * (N : ℝ) * (T : ℝ)) := by
            rw [hepsSq]
            field_simp [hn0PosR.ne', hMag.pMin_pos.ne']
          have hMon := mul_le_mul_of_nonneg_right h2Sr (sq_nonneg eps0)
          linarith
        calc
          μComp.real (Prod.mk r ⁻¹' pairSet)
              ≤ 2 * Real.exp (-2 * (sr.card : ℝ) * eps0 ^ 2) := hUnion
          _ ≤ 2 * Real.exp (-Real.log (6 * (N : ℝ) * (T : ℝ))) := by
              gcongr; linarith
          _ = 1 / (3 * (N : ℝ) * (T : ℝ)) := by
              rw [Real.exp_neg, Real.exp_log (by positivity [six_mul_nat_gt_one hN hT])]
              field_simp
              norm_num
      rw [← ofReal_measureReal (s := Prod.mk r ⁻¹' pairSet)]
      exact ENNReal.ofReal_le_ofReal hRealLe
    · have hEmpty : Prod.mk r ⁻¹' pairSet = ∅ := by
        ext c; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          pairSet]
        intro hc; exact hr hc.1
      rw [hEmpty, measure_empty]
      exact bot_le
  have hMeasLe : (μRel.prod μComp) pairSet ≤ ENNReal.ofReal (1 / (3 * (N : ℝ) * (T : ℝ))) := by
    rw [Measure.prod_apply hmPairSet]
    calc
      ∫⁻ r, μComp (Prod.mk r ⁻¹' pairSet) ∂μRel
          ≤ ∫⁻ _r, ENNReal.ofReal (1 / (3 * (N : ℝ) * (T : ℝ))) ∂μRel :=
            lintegral_mono hFiberLe
      _ = ENNReal.ofReal (1 / (3 * (N : ℝ) * (T : ℝ))) := by
            rw [lintegral_const, measure_univ, mul_one]
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hMeasLe

/-- Failure probability bound for (G3):
$\Pr(|\bar Y_i - w_i q_i(\mathcal{J}_{j(i)})| > 2 \epsilon_0) \le 1 / (3 N T)$. -/
theorem exploreObsMeasure_empGainBar_bad_le (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (hMag : MagnitudeCondition ϖ laws) {N s T n0 L i : ℕ}
    (hN : 1 ≤ N) (hT : 1 ≤ T) (hL : 1 ≤ L) (hs : 1 ≤ s) (hi : i ∈ pool N)
    (hn0 : 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / hMag.pMin ≤ (n0 : ℝ)) :
    (exploreObsMeasure ϖ laws N s n0 L).real
        {obsSeq | 2 * epsZero N T n0 hMag.pMin <
          |empGainBar N s n0 L obsSeq i -
            ϖ.itemValue i * ϖ.compliance (etcBatch N s (batchOf s i)) i|} ≤
      1 / (3 * (N : ℝ) * (T : ℝ)) := by
  let j := batchOf s i
  let n := exploreSessionsPerBatch n0 L
  let S := etcBatch N s j
  let eps0 := epsZero N T n0 hMag.pMin
  let muY := ϖ.itemValue i * ϖ.compliance S i
  obtain ⟨hpMinLe1, hn0Pos⟩ := one_le_n0_of_hn0 hMag hN hT i hn0
  have hnLe : n0 ≤ n := le_exploreSessionsPerBatch n0 hL
  have hnPos : 1 ≤ n := hn0Pos.trans hnLe
  have hnPosR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnPos
  have heps0Nonneg : 0 ≤ eps0 := epsZero_nonneg N T n0 hMag.pMin
  let gainSum : (Fin n → ObsSymbol × (Unit ⊕ ℝ)) → ℝ :=
    fun y ↦ ∑ k : Fin n, obsGain (y k)
  let obsSet : Set (Fin n → ObsSymbol × (Unit ⊕ ℝ)) :=
    {y | 2 * eps0 < |gainSum y / (n : ℝ) - muY|}
  have hmGainSum : Measurable gainSum :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_obsGain.comp (measurable_pi_apply k)
  have hmObsSet : MeasurableSet obsSet :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hmGainSum.div_const _).sub_const _))
  have hEvent : {obsSeq | 2 * eps0 <
      |empGainBar N s n0 L obsSeq i - ϖ.itemValue i * ϖ.compliance S i|} =
      batchObsSlice N s n0 L j i ⁻¹' obsSet := by
    ext obsSeq
    dsimp only [obsSet, batchObsSlice, gainSum, muY, j, S]
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, empGainBar_def]
  let Y0 : LatentDraw → ℝ := fun x ↦ if x.relevant && x.complied then x.gain else 0
  have hmY0 : Measurable Y0 := by
    have : Y0 = obsGain ∘ magObserveCell true := by
      ext x; dsimp [Y0]; rw [obsGain_magObserveCell_true]
    rw [this]; exact measurable_obsGain.comp (measurable_magObserveCell true)
  let μPi := latentBatchMeasure ϖ laws S i n
  have hPreLat : batchLatSlice n ⁻¹' obsSet =
      {x | 2 * eps0 < |(∑ k : Fin n, Y0 (x k)) / (n : ℝ) - muY|} := by
    ext x
    dsimp only [obsSet, batchLatSlice, gainSum, Y0]
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    simp only [obsGain_magObserveCell_true]
  have hSubTail :
      {x : Fin n → LatentDraw | 2 * eps0 < |(∑ k : Fin n, Y0 (x k)) / (n : ℝ) - muY|} ⊆
        {x | 2 * (n : ℝ) * eps0 ≤ ∑ k : Fin n, (Y0 (x k) - muY)} ∪
        {x | 2 * (n : ℝ) * eps0 ≤ ∑ k : Fin n, -(Y0 (x k) - muY)} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    have hMulGt : 2 * (n : ℝ) * eps0 < |(∑ k : Fin n, Y0 (x k)) - (n : ℝ) * muY| := by
      have hDiff : (∑ k : Fin n, Y0 (x k)) / (n : ℝ) - muY =
          ((∑ k : Fin n, Y0 (x k)) - (n : ℝ) * muY) / (n : ℝ) := by
        field_simp [hnPosR.ne']
      rw [hDiff, abs_div, abs_of_pos hnPosR, lt_div_iff₀ hnPosR] at hx
      linarith
    have hSum1 : ∑ k : Fin n, (Y0 (x k) - muY) = (∑ k : Fin n, Y0 (x k)) - (n : ℝ) * muY := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hSum2 : ∑ k : Fin n, -(Y0 (x k) - muY) = (n : ℝ) * muY - (∑ k : Fin n, Y0 (x k)) := by
      rw [Finset.sum_neg_distrib, hSum1]; ring
    rw [hSum1, hSum2]
    rcases le_total 0 ((∑ k : Fin n, Y0 (x k)) - (n : ℝ) * muY) with hNonneg | hNeg
    · exact Or.inl (by rw [abs_of_nonneg hNonneg] at hMulGt; exact hMulGt.le)
    · exact Or.inr (by rw [abs_of_nonpos hNeg] at hMulGt; linarith)
  have hMapReal := exploreObsMeasure_real_preimage_eq ϖ laws hs hi hmObsSet
  let Z : Fin n → (Fin n → LatentDraw) → ℝ := fun k x ↦ Y0 (x k) - muY
  have hIndepPos : iIndepFun Z μPi := by
    dsimp only [μPi]
    rw [latentBatchMeasure_def, ← Measure.infinitePi_eq_pi]
    exact iIndepFun_infinitePi (X := fun (_ : Fin n) (x : LatentDraw) ↦ Y0 x - muY)
      fun _ ↦ hmY0.sub_const muY
  have hIndepNeg : iIndepFun (fun k x ↦ -(Z k x)) μPi := by
    dsimp only [μPi]
    rw [latentBatchMeasure_def, ← Measure.infinitePi_eq_pi]
    exact iIndepFun_infinitePi (X := fun (_ : Fin n) (x : LatentDraw) ↦ -(Y0 x - muY))
      fun _ ↦ (hmY0.sub_const muY).neg
  have hMeanK : ∀ k : Fin n, ∫ x : Fin n → LatentDraw, Y0 (x k) ∂μPi = muY := fun k ↦ by
    have hEval : μPi.map (fun x : Fin n → LatentDraw ↦ x k) = cellMeasure ϖ laws S i := by
      dsimp only [μPi]; rw [latentBatchMeasure_def]
      exact (measurePreserving_eval (fun _ : Fin n ↦ cellMeasure ϖ laws S i) k).map_eq
    have hInt : ∫ x : Fin n → LatentDraw, Y0 (x k) ∂μPi =
        ∫ z : LatentDraw, Y0 z ∂(μPi.map (fun x : Fin n → LatentDraw ↦ x k)) :=
      (integral_map (measurable_pi_apply k).aemeasurable hmY0.aestronglyMeasurable).symm
    rw [hInt, hEval]
    exact integral_gain_cellMeasure ϖ laws S i
  have hOne : ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = (1 : ℝ≥0) := by ext; norm_num
  have hSubGPos : ∀ k ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Z k) 1 μPi := by
    intro k _
    have hmK : AEMeasurable (fun x : Fin n → LatentDraw ↦ Y0 (x k)) μPi :=
      (hmY0.comp (measurable_pi_apply k)).aemeasurable
    have hMp :
        MeasurePreserving (fun x : Fin n → LatentDraw ↦ x k) μPi (cellMeasure ϖ laws S i) := by
      dsimp only [μPi]; rw [latentBatchMeasure_def]
      exact measurePreserving_eval (fun _ : Fin n ↦ cellMeasure ϖ laws S i) k
    have hbK : ∀ᵐ x : Fin n → LatentDraw ∂μPi, Y0 (x k) ∈ Set.Icc (-1 : ℝ) 1 :=
      hMp.quasiMeasurePreserving.ae (cellMeasure_gain_mem_Icc ϖ laws hMag S i)
    have hRaw := hasSubgaussianMGF_of_mem_Icc hmK hbK
    rw [hMeanK k, hOne] at hRaw
    exact hRaw
  have hSubGNeg : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (fun x ↦ -(Z k x)) 1 μPi :=
    fun k hk ↦ (hSubGPos k hk).neg
  have hThrNonneg : 0 ≤ 2 * (n : ℝ) * eps0 := by positivity
  have hTail1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndepPos hSubGPos hThrNonneg
  have hTail2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndepNeg hSubGNeg hThrNonneg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    NNReal.coe_natCast] at hTail1 hTail2
  have hExpEq : -(2 * (n : ℝ) * eps0) ^ 2 / (2 * (n : ℝ)) = -2 * (n : ℝ) * eps0 ^ 2 := by
    field_simp [hnPosR.ne']
  rw [hExpEq] at hTail1 hTail2
  rw [hEvent, hMapReal, hPreLat]
  calc
    μPi.real {x | 2 * eps0 < |(∑ k : Fin n, Y0 (x k)) / (n : ℝ) - muY|}
        ≤ μPi.real ({x | 2 * (n : ℝ) * eps0 ≤ ∑ k : Fin n, Z k x} ∪
            {x | 2 * (n : ℝ) * eps0 ≤ ∑ k : Fin n, -(Z k x)}) :=
          measureReal_mono hSubTail (measure_ne_top _ _)
    _ ≤ μPi.real {x | 2 * (n : ℝ) * eps0 ≤ ∑ k : Fin n, Z k x} +
          μPi.real {x | 2 * (n : ℝ) * eps0 ≤ ∑ k : Fin n, -(Z k x)} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * (n : ℝ) * eps0 ^ 2) := by
        linarith
    _ ≤ 2 * Real.exp (-Real.log (6 * (N : ℝ) * (T : ℝ))) := by
        have hnR : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnLe
        have hn0PosR : (0 : ℝ) < (n0 : ℝ) := by exact_mod_cast hn0Pos
        have hLogNonneg : 0 ≤ Real.log (6 * (N : ℝ) * (T : ℝ)) := (log_six_mul_pos hN hT).le
        have hepsSq : eps0 ^ 2 = Real.log (6 * (N : ℝ) * (T : ℝ)) / ((n0 : ℝ) * hMag.pMin) := by
          dsimp [eps0]
          rw [epsZero_def,
            Real.sq_sqrt (div_nonneg hLogNonneg (mul_nonneg hn0PosR.le hMag.pMin_pos.le))]
        have hGe : Real.log (6 * (N : ℝ) * (T : ℝ)) ≤ 2 * (n : ℝ) * eps0 ^ 2 := by
          have h1 : (n0 : ℝ) * hMag.pMin ≤ (n : ℝ) * 1 :=
            mul_le_mul hnR hpMinLe1 hMag.pMin_pos.le hnPosR.le
          have h2 : (n0 : ℝ) * hMag.pMin * eps0 ^ 2 = Real.log (6 * (N : ℝ) * (T : ℝ)) := by
            rw [hepsSq]
            field_simp [hn0PosR.ne', hMag.pMin_pos.ne']
          have h3 : (n0 : ℝ) * hMag.pMin ≤ 2 * (n : ℝ) := by linarith
          nlinarith [sq_nonneg eps0]
        gcongr
        linarith
    _ = 1 / (3 * (N : ℝ) * (T : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity [six_mul_nat_gt_one hN hT])]
        field_simp
        norm_num

/-- Union bound over all $i \in [N]$ and (G1)--(G3):
$\Pr(\mathcal{G}_0^c) \le 5 / (6 T)$ whenever $n_0 \ge 8 \ln(6 N T) / p_{\min}$. -/
theorem exploreObsMeasure_compl_goodBatchEvent_le (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (hMag : MagnitudeCondition ϖ laws) {N s T n0 L : ℕ}
    (hN : 1 ≤ N) (hT : 1 ≤ T) (hL : 1 ≤ L) (hs : 1 ≤ s)
    (hn0 : 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / hMag.pMin ≤ (n0 : ℝ)) :
    (exploreObsMeasure ϖ laws N s n0 L).real (goodBatchEvent ϖ N s T hMag.pMin n0 L)ᶜ ≤
      5 / (6 * (T : ℝ)) := by
  let μ := exploreObsMeasure ϖ laws N s n0 L
  let B1 : ℕ → Set (Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ)) := fun i ↦
    {obsSeq | (empRelevantCount N s n0 L obsSeq i : ℝ) <
      (exploreSessionsPerBatch n0 L : ℝ) * ϖ.relevanceProb i / 2}
  let B2 : ℕ → Set (Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ)) := fun i ↦
    {obsSeq |
      (exploreSessionsPerBatch n0 L : ℝ) * ϖ.relevanceProb i / 2 ≤
        (empRelevantCount N s n0 L obsSeq i : ℝ) ∧
      epsZero N T n0 hMag.pMin <
        |empCompliance N s n0 L obsSeq i - ϖ.compliance (etcBatch N s (batchOf s i)) i|}
  let B3 : ℕ → Set (Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ)) := fun i ↦
    {obsSeq | 2 * epsZero N T n0 hMag.pMin <
      |empGainBar N s n0 L obsSeq i -
        ϖ.itemValue i * ϖ.compliance (etcBatch N s (batchOf s i)) i|}
  have hSub : (goodBatchEvent ϖ N s T hMag.pMin n0 L)ᶜ ⊆
      ⋃ i ∈ pool N, (B1 i ∪ B2 i ∪ B3 i) := by
    intro obsSeq hObs
    rw [Set.mem_compl_iff, goodBatchEvent_def, Set.mem_ofPred_eq] at hObs
    push Not at hObs
    obtain ⟨i, hi, hBad⟩ := hObs
    refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
    by_cases h1 : (exploreSessionsPerBatch n0 L : ℝ) * ϖ.relevanceProb i / 2 ≤
        (empRelevantCount N s n0 L obsSeq i : ℝ)
    · have h23 := hBad h1
      by_cases h2 :
          |empCompliance N s n0 L obsSeq i - ϖ.compliance (etcBatch N s (batchOf s i)) i| ≤
            epsZero N T n0 hMag.pMin
      · exact Or.inr (h23 h2)
      · exact Or.inl (Or.inr ⟨h1, lt_of_not_ge h2⟩)
    · exact Or.inl (Or.inl (lt_of_not_ge h1))
  have hItemLe : ∀ i ∈ pool N, μ.real (B1 i ∪ B2 i ∪ B3 i) ≤ 5 / (6 * (N : ℝ) * (T : ℝ)) := by
    intro i hi
    have hb1 := exploreObsMeasure_relevantCount_lt_le ϖ laws hMag hN hT hL hs hi hn0
    have hb2 := exploreObsMeasure_empCompliance_bad_le ϖ laws hMag hN hT hL hs hi hn0
    have hb3 := exploreObsMeasure_empGainBar_bad_le ϖ laws hMag hN hT hL hs hi hn0
    have hUnion12 : μ.real ((B1 i ∪ B2 i) ∪ B3 i) ≤ μ.real (B1 i ∪ B2 i) + μ.real (B3 i) :=
      measureReal_union_le _ _
    have hUnion1 : μ.real (B1 i ∪ B2 i) ≤ μ.real (B1 i) + μ.real (B2 i) :=
      measureReal_union_le _ _
    have hSum : 1 / (6 * (N : ℝ) * (T : ℝ)) + 1 / (3 * (N : ℝ) * (T : ℝ)) +
        1 / (3 * (N : ℝ) * (T : ℝ)) = 5 / (6 * (N : ℝ) * (T : ℝ)) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
      field_simp [hNpos.ne', hTpos.ne']
      norm_num
    linarith
  have hUnion : μ.real (⋃ i ∈ pool N, (B1 i ∪ B2 i ∪ B3 i)) ≤
      ∑ i ∈ pool N, μ.real (B1 i ∪ B2 i ∪ B3 i) :=
    measureReal_biUnion_finset_le (pool N) fun i ↦ B1 i ∪ B2 i ∪ B3 i
  calc
    μ.real (goodBatchEvent ϖ N s T hMag.pMin n0 L)ᶜ
        ≤ μ.real (⋃ i ∈ pool N, (B1 i ∪ B2 i ∪ B3 i)) :=
          measureReal_mono hSub (measure_ne_top _ _)
    _ ≤ ∑ i ∈ pool N, μ.real (B1 i ∪ B2 i ∪ B3 i) := hUnion
    _ ≤ ∑ _i ∈ pool N, (5 / (6 * (N : ℝ) * (T : ℝ))) := Finset.sum_le_sum hItemLe
    _ = 5 / (6 * (T : ℝ)) := by
        rw [Finset.sum_const, card_pool, nsmul_eq_mul]
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
        field_simp [hNpos.ne', hTpos.ne']

/-! ### Deterministic Estimation Bounds on $\mathcal{G}_0$ (`lem:batch`, `lem:plugin`) -/

section DeterministicBounds

variable {M : SharedDilutionModel} {s : ℕ} (hTied : TiedLoadsCondition M s)

/-- Deterministic batch-load bound (`lem:batch`): on $\mathcal{G}_0$,
$|\hat A_j - A(\mathcal{J}_j)| \le \epsilon_A$ for every $j < J$. -/
theorem abs_estBatchLoad_sub_le (ϖ : FeedbackChannel)
    (hComp : ∀ S i, ϖ.compliance S i = M.compliance S i)
    {N T n0 L : ℕ} {pMin : ℝ} (hs : 1 ≤ s)
    {obsSeq : Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ)}
    (hGood : obsSeq ∈ goodBatchEvent ϖ N s T pMin n0 L)
    (j : ℕ) :
    |estBatchLoad hTied N (empCompliance N s n0 L obsSeq) j - M.fileLoad (etcBatch N s j)| ≤
      epsA hTied N T pMin n0 := by
  let S := etcBatch N s j
  let qHat := empCompliance N s n0 L obsSeq
  let Aj := M.fileLoad S
  have hAjMem : Aj ∈ Set.Icc 0 (xBatch hTied) := fileLoad_etcBatch_mem_Icc hTied N j
  have hGAjMem : GCurve M Aj ∈ Set.Icc 0 (GCurve M (xBatch hTied)) := by
    rw [← image_GCurve_Icc hTied]; exact ⟨Aj, hAjMem, rfl⟩
  have hTotEq : (∑ l ∈ S, M.compliance S l) / hTied.lambda = GCurve M Aj := by
    have hTot := totalCompliance_eq_lambda_mul_GCurve hTied S
    rw [AssortmentModel.totalCompliance_def, SharedDilutionModel.toAssortmentModel_compliance,
      totalCompliance_def] at hTot
    have hNe : hTied.lambda ≠ 0 := hTied.lambda_pos.ne'
    rw [hTot, mul_div_cancel_left₀ _ hNe]
  have hItemErr : ∀ l ∈ S, |qHat l - M.compliance S l| ≤ epsZero N T n0 pMin := by
    rw [goodBatchEvent_def, Set.mem_ofPred_eq] at hGood
    intro l hl
    obtain ⟨hlPool, hlBatch⟩ := (mem_etcBatch_iff_batchOf hs).mp hl
    have hG := hGood l hlPool
    simpa [qHat, hlBatch, hComp] using hG.2.1
  have hSumErr :
      |(∑ l ∈ S, qHat l) / hTied.lambda - GCurve M Aj| ≤
        (s : ℝ) * epsZero N T n0 pMin / hTied.lambda := by
    rw [← hTotEq, ← sub_div, abs_div, abs_of_pos hTied.lambda_pos, ← Finset.sum_sub_distrib]
    refine div_le_div_of_nonneg_right ?_ hTied.lambda_pos.le
    calc
      |∑ l ∈ S, (qHat l - M.compliance S l)|
          ≤ ∑ l ∈ S, |qHat l - M.compliance S l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ S, epsZero N T n0 pMin := Finset.sum_le_sum hItemErr
      _ = (S.card : ℝ) * epsZero N T n0 pMin := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s : ℝ) * epsZero N T n0 pMin :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_etcBatch_le N s j))
            (epsZero_nonneg N T n0 pMin)
  have hClipErr :
      |clipIcc 0 (GCurve M (xBatch hTied)) ((∑ l ∈ S, qHat l) / hTied.lambda) - GCurve M Aj| ≤
        (s : ℝ) * epsZero N T n0 pMin / hTied.lambda :=
    (abs_clipIcc_sub_le_of_mem_Icc _ hGAjMem).trans hSumErr
  calc
    |estBatchLoad hTied N qHat j - Aj|
        = |invGCurve hTied (clipIcc 0 (GCurve M (xBatch hTied))
            ((∑ l ∈ S, qHat l) / hTied.lambda)) - invGCurve hTied (GCurve M Aj)| := by
          rw [estBatchLoad_def, invGCurve_GCurve hTied hAjMem]
    _ ≤ |clipIcc 0 (GCurve M (xBatch hTied)) ((∑ l ∈ S, qHat l) / hTied.lambda) - GCurve M Aj| /
          gammaBatch hTied := abs_invGCurve_sub_le hTied _ _
    _ ≤ ((s : ℝ) * epsZero N T n0 pMin / hTied.lambda) / gammaBatch hTied :=
        div_le_div_of_nonneg_right hClipErr (gammaBatch_pos hTied).le
    _ = epsA hTied N T pMin n0 := by
        rw [epsA_def, div_div]

/-- Deterministic item-load bound (`lem:batch`): on $\mathcal{G}_0$,
$|\hat a_i - a_i| \le \epsilon_a$ for every $i \in [N]$. -/
theorem abs_estItemLoad_sub_le (ϖ : FeedbackChannel)
    (hComp : ∀ S i, ϖ.compliance S i = M.compliance S i)
    {N T n0 L : ℕ} {pMin : ℝ} (hs : 1 ≤ s)
    {obsSeq : Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ)}
    (hGood : obsSeq ∈ goodBatchEvent ϖ N s T pMin n0 L)
    {i : ℕ} (hi : i ∈ pool N) :
    |estItemLoad hTied N (empCompliance N s n0 L obsSeq) i - M.attentionLoad i| ≤
      epsItemA hTied N T pMin n0 := by
  let j := batchOf s i
  let S := etcBatch N s j
  let qHat := empCompliance N s n0 L obsSeq
  let aHatBatch := estBatchLoad hTied N qHat j
  let Aj := M.fileLoad S
  have hiS : i ∈ S := mem_etcBatch_batchOf hs hi
  have hAHatMem : aHatBatch ∈ Set.Icc 0 (xBatch hTied) := estBatchLoad_mem_Icc hTied N qHat j
  have hAjMem : Aj ∈ Set.Icc 0 (xBatch hTied) := fileLoad_etcBatch_mem_Icc hTied N j
  have hgHatPos : 0 < M.dilutionCurve aHatBatch := M.dilutionCurve_pos _ hAHatMem.1
  have hgAjPos : 0 < M.dilutionCurve Aj := M.dilutionCurve_pos _ hAjMem.1
  have hgsLe : gMinBatch hTied ≤ M.dilutionCurve aHatBatch :=
    gMinBatch_le_dilutionCurve hTied hAHatMem
  have hBatchErr : |aHatBatch - Aj| ≤ epsA hTied N T pMin n0 :=
    abs_estBatchLoad_sub_le hTied ϖ hComp hs hGood j
  have hInvDiff : |1 / M.dilutionCurve aHatBatch - 1 / M.dilutionCurve Aj| ≤
      invGLipschitz hTied * epsA hTied N T pMin n0 :=
    (abs_one_div_dilutionCurve_sub_le hTied hAHatMem hAjMem).trans
      (mul_le_mul_of_nonneg_left hBatchErr (nonneg_invGLipschitz hTied))
  have hqiEq : M.compliance S i = hTied.lambda * M.attentionLoad i * M.dilutionCurve Aj := by
    rw [M.compliance_of_mem hiS, hTied.tied_eq i]
  have hqiNonneg : 0 ≤ M.compliance S i := M.compliance_nonneg S i
  have hqiLeOne : M.compliance S i ≤ 1 := (M.compliance_lt_one S i).le
  have hqErr : |qHat i - M.compliance S i| ≤ epsZero N T n0 pMin := by
    rw [goodBatchEvent_def, Set.mem_ofPred_eq] at hGood
    have hG := hGood i hi
    simpa [qHat, j, S, hComp] using hG.2.1
  have hDecomp :
      qHat i / (hTied.lambda * M.dilutionCurve aHatBatch) - M.attentionLoad i =
        (qHat i - M.compliance S i) / (hTied.lambda * M.dilutionCurve aHatBatch) +
          (M.compliance S i / hTied.lambda) *
            (1 / M.dilutionCurve aHatBatch - 1 / M.dilutionCurve Aj) := by
    rw [hqiEq]
    have hLamNe : hTied.lambda ≠ 0 := hTied.lambda_pos.ne'
    have hg1Ne : M.dilutionCurve aHatBatch ≠ 0 := hgHatPos.ne'
    have hg2Ne : M.dilutionCurve Aj ≠ 0 := hgAjPos.ne'
    field_simp [hLamNe, hg1Ne, hg2Ne]
    ring
  have hTerm1 :
      |(qHat i - M.compliance S i) / (hTied.lambda * M.dilutionCurve aHatBatch)| ≤
        epsZero N T n0 pMin / (hTied.lambda * gMinBatch hTied) := by
    rw [abs_div, abs_of_pos (mul_pos hTied.lambda_pos hgHatPos)]
    exact div_le_div₀ (epsZero_nonneg N T n0 pMin) hqErr
      (mul_pos hTied.lambda_pos (gMinBatch_pos hTied))
      (mul_le_mul_of_nonneg_left hgsLe hTied.lambda_pos.le)
  have hTerm2 :
      |(M.compliance S i / hTied.lambda) *
          (1 / M.dilutionCurve aHatBatch - 1 / M.dilutionCurve Aj)| ≤
        invGLipschitz hTied / hTied.lambda * epsA hTied N T pMin n0 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hqiNonneg hTied.lambda_pos.le)]
    calc
      (M.compliance S i / hTied.lambda) *
          |1 / M.dilutionCurve aHatBatch - 1 / M.dilutionCurve Aj|
          ≤ (1 / hTied.lambda) * (invGLipschitz hTied * epsA hTied N T pMin n0) :=
            mul_le_mul (div_le_div_of_nonneg_right hqiLeOne hTied.lambda_pos.le) hInvDiff
              (abs_nonneg _) (div_nonneg zero_le_one hTied.lambda_pos.le)
      _ = invGLipschitz hTied / hTied.lambda * epsA hTied N T pMin n0 := by ring
  have hRawErr : |qHat i / (hTied.lambda * M.dilutionCurve aHatBatch) - M.attentionLoad i| ≤
      epsItemA hTied N T pMin n0 := by
    rw [hDecomp, epsItemA_def]
    exact (abs_add_le _ _).trans (add_le_add hTerm1 hTerm2)
  have hAiMem : M.attentionLoad i ∈ Set.Icc 0 hTied.aMax :=
    ⟨(M.attentionLoad_pos i).le, hTied.attentionLoad_le_aMax i⟩
  rw [estItemLoad_def]
  exact (abs_clipIcc_sub_le_of_mem_Icc _ hAiMem).trans hRawErr

/-- Deterministic item-value bound (`lem:batch`): on $\mathcal{G}_0$,
$|\hat\beta_i - \beta_i| \le \epsilon_\beta$ for every $i \in [N]$. -/
theorem abs_estBeta_sub_le (ϖ : FeedbackChannel)
    (hComp : ∀ S i, ϖ.compliance S i = M.compliance S i)
    (hVal : ∀ i, ϖ.itemValue i = M.toAssortmentModel.itemValue i)
    {N T n0 L : ℕ} {pMin : ℝ}
    (hw : ∀ i ∈ pool N, |M.toAssortmentModel.itemValue i| ≤ 1)
    (hs : 1 ≤ s)
    {obsSeq : Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ)}
    (hGood : obsSeq ∈ goodBatchEvent ϖ N s T pMin n0 L)
    {i : ℕ} (hi : i ∈ pool N) :
    |estBeta hTied N (empCompliance N s n0 L obsSeq) (empGainBar N s n0 L obsSeq) i -
        targetBeta M i| ≤
      epsBeta hTied N T pMin n0 := by
  let j := batchOf s i
  let S := etcBatch N s j
  let qHat := empCompliance N s n0 L obsSeq
  let yBar := empGainBar N s n0 L obsSeq
  let aHatBatch := estBatchLoad hTied N qHat j
  let Aj := M.fileLoad S
  let muI := M.toAssortmentModel.itemValue i * M.compliance S i
  have hiS : i ∈ S := mem_etcBatch_batchOf hs hi
  have hAHatMem : aHatBatch ∈ Set.Icc 0 (xBatch hTied) := estBatchLoad_mem_Icc hTied N qHat j
  have hAjMem : Aj ∈ Set.Icc 0 (xBatch hTied) := fileLoad_etcBatch_mem_Icc hTied N j
  have hgHatPos : 0 < M.dilutionCurve aHatBatch := M.dilutionCurve_pos _ hAHatMem.1
  have hgAjPos : 0 < M.dilutionCurve Aj := M.dilutionCurve_pos _ hAjMem.1
  have hgsLe : gMinBatch hTied ≤ M.dilutionCurve aHatBatch :=
    gMinBatch_le_dilutionCurve hTied hAHatMem
  have hBatchErr : |aHatBatch - Aj| ≤ epsA hTied N T pMin n0 :=
    abs_estBatchLoad_sub_le hTied ϖ hComp hs hGood j
  have hInvDiff : |1 / M.dilutionCurve aHatBatch - 1 / M.dilutionCurve Aj| ≤
      invGLipschitz hTied * epsA hTied N T pMin n0 :=
    (abs_one_div_dilutionCurve_sub_le hTied hAHatMem hAjMem).trans
      (mul_le_mul_of_nonneg_left hBatchErr (nonneg_invGLipschitz hTied))
  have hMuEq : muI = targetBeta M i * M.dilutionCurve Aj := by
    rw [show muI = M.toAssortmentModel.itemValue i * M.compliance S i from rfl,
      M.compliance_of_mem hiS, targetBeta_def]
    ring
  have hMuAbs : |muI| ≤ 1 := by
    rw [show muI = M.toAssortmentModel.itemValue i * M.compliance S i from rfl, abs_mul,
      abs_of_nonneg (M.compliance_nonneg S i)]
    exact (mul_le_mul (hw i hi) (M.compliance_lt_one S i).le (M.compliance_nonneg S i)
      zero_le_one).trans_eq (mul_one _)
  have hYErr : |yBar i - muI| ≤ 2 * epsZero N T n0 pMin := by
    rw [goodBatchEvent_def, Set.mem_ofPred_eq] at hGood
    have hG := hGood i hi
    simpa [yBar, muI, j, S, hVal, hComp] using hG.2.2
  have hDecomp :
      estBeta hTied N qHat yBar i - targetBeta M i =
        (yBar i - muI) / M.dilutionCurve aHatBatch +
          muI * (1 / M.dilutionCurve aHatBatch - 1 / M.dilutionCurve Aj) := by
    rw [estBeta_def, hMuEq, show estBatchLoad hTied N qHat (batchOf s i) = aHatBatch from rfl]
    have hg1Ne : M.dilutionCurve aHatBatch ≠ 0 := hgHatPos.ne'
    have hg2Ne : M.dilutionCurve Aj ≠ 0 := hgAjPos.ne'
    field_simp [hg1Ne, hg2Ne]
    ring
  have hTerm1 : |(yBar i - muI) / M.dilutionCurve aHatBatch| ≤
      2 * epsZero N T n0 pMin / gMinBatch hTied := by
    rw [abs_div, abs_of_pos hgHatPos]
    exact div_le_div₀ (mul_nonneg zero_le_two (epsZero_nonneg N T n0 pMin)) hYErr
      (gMinBatch_pos hTied) hgsLe
  have hTerm2 : |muI * (1 / M.dilutionCurve aHatBatch - 1 / M.dilutionCurve Aj)| ≤
      invGLipschitz hTied * epsA hTied N T pMin n0 := by
    rw [abs_mul]
    exact (mul_le_mul hMuAbs hInvDiff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [hDecomp, epsBeta_def]
  exact (abs_add_le _ _).trans (add_le_add hTerm1 hTerm2)

/-- Combined Lemma C.10 (`lem:batch`): when $n_0 \ge 8 \ln(6 N T) / p_{\min}$,
$\Pr(\mathcal{G}_0^c) \le 5 / (6 T)$, and on $\mathcal{G}_0$ every batch $j$ satisfies
$|\hat A_j - A(\mathcal{J}_j)| \le \epsilon_A$ and every $i \in [N]$ satisfies
$|\hat a_i - a_i| \le \epsilon_a$ and $|\hat\beta_i - \beta_i| \le \epsilon_\beta$. -/
theorem batch_error_bounds (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (hMag : MagnitudeCondition ϖ laws)
    (hComp : ∀ S i, ϖ.compliance S i = M.compliance S i)
    (hVal : ∀ i, ϖ.itemValue i = M.toAssortmentModel.itemValue i)
    {N T n0 L : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) (hL : 1 ≤ L) (hs : 1 ≤ s)
    (hn0 : 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / hMag.pMin ≤ (n0 : ℝ)) :
    (exploreObsMeasure ϖ laws N s n0 L).real (goodBatchEvent ϖ N s T hMag.pMin n0 L)ᶜ ≤
        5 / (6 * (T : ℝ)) ∧
      ∀ obsSeq ∈ goodBatchEvent ϖ N s T hMag.pMin n0 L,
        (∀ j, |estBatchLoad hTied N (empCompliance N s n0 L obsSeq) j -
            M.fileLoad (etcBatch N s j)| ≤ epsA hTied N T hMag.pMin n0) ∧
        (∀ i ∈ pool N,
          |estItemLoad hTied N (empCompliance N s n0 L obsSeq) i - M.attentionLoad i| ≤
            epsItemA hTied N T hMag.pMin n0 ∧
          |estBeta hTied N (empCompliance N s n0 L obsSeq) (empGainBar N s n0 L obsSeq) i -
            targetBeta M i| ≤ epsBeta hTied N T hMag.pMin n0) := by
  refine ⟨exploreObsMeasure_compl_goodBatchEvent_le ϖ laws hMag hN hT hL hs hn0, ?_⟩
  intro obsSeq hGood
  have hw : ∀ i ∈ pool N, |M.toAssortmentModel.itemValue i| ≤ 1 := fun i _ ↦ by
    rw [← hVal i]; exact hMag.abs_itemValue_le_one i
  refine ⟨fun j ↦ abs_estBatchLoad_sub_le hTied ϖ hComp hs hGood j, fun i hi ↦ ?_⟩
  exact ⟨abs_estItemLoad_sub_le hTied ϖ hComp hs hGood hi,
    abs_estBeta_sub_le hTied ϖ hComp hVal hw hs hGood hi⟩

/-- Lemma C.11 (`lem:plugin`, plug-in stability): on $\mathcal{G}_0$, every $S \subseteq [N]$
with $|S| \le n_B$ satisfies
$|\hat R(S) - R(S)| \le |S| \varepsilon_{\mathrm{SD}}(n_0)$. -/
theorem abs_estNetValue_sub_le (ϖ : FeedbackChannel)
    (hComp : ∀ S i, ϖ.compliance S i = M.compliance S i)
    (hVal : ∀ i, ϖ.itemValue i = M.toAssortmentModel.itemValue i)
    {N T n0 L nB : ℕ} {pMin : ℝ}
    (hw : ∀ i ∈ pool N, |M.toAssortmentModel.itemValue i| ≤ 1)
    (hs : 1 ≤ s)
    {obsSeq : Fin (etcBatchCount N s * exploreSessionsPerBatch n0 L) →
      ℕ → ObsSymbol × (Unit ⊕ ℝ)}
    (hGood : obsSeq ∈ goodBatchEvent ϖ N s T pMin n0 L)
    {S : Finset ℕ} (hSPool : S ⊆ pool N) (hSCard : S.card ≤ nB) :
    |estNetValue hTied N (empCompliance N s n0 L obsSeq) (empGainBar N s n0 L obsSeq) S -
        M.toAssortmentModel.netValue S| ≤
      (S.card : ℝ) * epsSD hTied N T nB pMin n0 := by
  let qHat := empCompliance N s n0 L obsSeq
  let yBar := empGainBar N s n0 L obsSeq
  let aHatS := estFileLoad hTied N qHat S
  let aS := M.fileLoad S
  let xB := (nB : ℝ) * hTied.aMax
  have hxBNonneg : 0 ≤ xB := mul_nonneg (Nat.cast_nonneg nB) hTied.aMax_pos.le
  have hSCardLe : (S.card : ℝ) * hTied.aMax ≤ xB :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSCard) hTied.aMax_pos.le
  have haHatMem : aHatS ∈ Set.Icc 0 xB := by
    have hMem := estFileLoad_mem_Icc hTied N qHat S
    exact ⟨hMem.1, hMem.2.trans hSCardLe⟩
  have haSMem : aS ∈ Set.Icc 0 xB :=
    ⟨M.fileLoad_nonneg S, (fileLoad_le_card_mul_aMax hTied S).trans hSCardLe⟩
  have hLoadErr : |aHatS - aS| ≤ (S.card : ℝ) * epsItemA hTied N T pMin n0 := by
    rw [show aHatS = ∑ i ∈ S, estItemLoad hTied N qHat i from estFileLoad_def hTied N qHat S,
      show aS = ∑ i ∈ S, M.attentionLoad i from SharedDilutionModel.fileLoad_def M S,
      ← Finset.sum_sub_distrib]
    calc
      |∑ i ∈ S, (estItemLoad hTied N qHat i - M.attentionLoad i)|
          ≤ ∑ i ∈ S, |estItemLoad hTied N qHat i - M.attentionLoad i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, epsItemA hTied N T pMin n0 :=
          Finset.sum_le_sum fun i hi ↦ abs_estItemLoad_sub_le hTied ϖ hComp hs hGood (hSPool hi)
      _ = (S.card : ℝ) * epsItemA hTied N T pMin n0 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hDecomp :
      estNetValue hTied N qHat yBar S - M.toAssortmentModel.netValue S =
        M.dilutionCurve aHatS * (∑ i ∈ S, (estBeta hTied N qHat yBar i - targetBeta M i)) +
          (M.dilutionCurve aHatS - M.dilutionCurve aS) * (∑ i ∈ S, targetBeta M i) := by
    rw [estNetValue_def, netValue_eq_targetBeta, Finset.sum_sub_distrib]
    ring
  have hgAbsLe1 : |M.dilutionCurve aHatS| ≤ 1 := by
    rw [abs_of_pos (M.dilutionCurve_pos _ haHatMem.1)]
    exact M.dilutionCurve_le_one _ haHatMem.1
  have hTerm1 :
      |M.dilutionCurve aHatS * (∑ i ∈ S, (estBeta hTied N qHat yBar i - targetBeta M i))| ≤
        (S.card : ℝ) * epsBeta hTied N T pMin n0 := by
    rw [abs_mul]
    have hBetaSum :
        |∑ i ∈ S, (estBeta hTied N qHat yBar i - targetBeta M i)| ≤
          (S.card : ℝ) * epsBeta hTied N T pMin n0 := by
      calc
        |∑ i ∈ S, (estBeta hTied N qHat yBar i - targetBeta M i)|
            ≤ ∑ i ∈ S, |estBeta hTied N qHat yBar i - targetBeta M i| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ S, epsBeta hTied N T pMin n0 := Finset.sum_le_sum fun i hi ↦
            abs_estBeta_sub_le hTied ϖ hComp hVal hw hs hGood (hSPool hi)
        _ = (S.card : ℝ) * epsBeta hTied N T pMin n0 := by rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul hgAbsLe1 hBetaSum (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hSumBetaLe : |∑ i ∈ S, targetBeta M i| ≤ hTied.lambda * aS := by
    calc
      |∑ i ∈ S, targetBeta M i|
          ≤ ∑ i ∈ S, |targetBeta M i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ S, hTied.lambda * |M.toAssortmentModel.itemValue i| * M.attentionLoad i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [targetBeta_eq_lambda_mul hTied i, abs_mul, abs_mul,
            abs_of_pos hTied.lambda_pos, abs_of_pos (M.attentionLoad_pos i)]
      _ ≤ ∑ i ∈ S, hTied.lambda * 1 * M.attentionLoad i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hwLe := hw i (hSPool hi)
          have haPos := (M.attentionLoad_pos i).le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hwLe hTied.lambda_pos.le) haPos
      _ = hTied.lambda * aS := by
          simp only [mul_one, ← Finset.mul_sum, SharedDilutionModel.fileLoad_def, aS]
  have hTerm2 :
      |(M.dilutionCurve aHatS - M.dilutionCurve aS) * (∑ i ∈ S, targetBeta M i)| ≤
        (S.card : ℝ) * (hTied.lambda * scaledGLipschitz M xB * epsItemA hTied N T pMin n0) := by
    rw [abs_mul]
    have hMulCurve : aS * |M.dilutionCurve aHatS - M.dilutionCurve aS| ≤
        scaledGLipschitz M xB * |aHatS - aS| :=
      mul_abs_dilutionCurve_sub_le hTied hxBNonneg haSMem haHatMem
    calc
      |M.dilutionCurve aHatS - M.dilutionCurve aS| * |∑ i ∈ S, targetBeta M i|
          ≤ |M.dilutionCurve aHatS - M.dilutionCurve aS| * (hTied.lambda * aS) :=
            mul_le_mul_of_nonneg_left hSumBetaLe (abs_nonneg _)
      _ = hTied.lambda * (aS * |M.dilutionCurve aHatS - M.dilutionCurve aS|) := by ring
      _ ≤ hTied.lambda * (scaledGLipschitz M xB * |aHatS - aS|) :=
            mul_le_mul_of_nonneg_left hMulCurve hTied.lambda_pos.le
      _ ≤ hTied.lambda * (scaledGLipschitz M xB * ((S.card : ℝ) * epsItemA hTied N T pMin n0)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hLoadErr (nonneg_scaledGLipschitz M xB))
              hTied.lambda_pos.le
      _ = (S.card : ℝ) * (hTied.lambda * scaledGLipschitz M xB * epsItemA hTied N T pMin n0) := by
            ring
  rw [hDecomp]
  calc
    |M.dilutionCurve aHatS * (∑ i ∈ S, (estBeta hTied N qHat yBar i - targetBeta M i)) +
        (M.dilutionCurve aHatS - M.dilutionCurve aS) * (∑ i ∈ S, targetBeta M i)|
        ≤ |M.dilutionCurve aHatS * (∑ i ∈ S, (estBeta hTied N qHat yBar i - targetBeta M i))| +
          |(M.dilutionCurve aHatS - M.dilutionCurve aS) * (∑ i ∈ S, targetBeta M i)| :=
          abs_add_le _ _
    _ ≤ (S.card : ℝ) * epsBeta hTied N T pMin n0 +
          (S.card : ℝ) * (hTied.lambda * scaledGLipschitz M xB * epsItemA hTied N T pMin n0) :=
          add_le_add hTerm1 hTerm2
    _ = (S.card : ℝ) *
          (epsBeta hTied N T pMin n0 +
            hTied.lambda * scaledGLipschitz M ((nB : ℝ) * hTied.aMax) *
              epsItemA hTied N T pMin n0) := by
          dsimp only [xB]; ring
    _ = (S.card : ℝ) * epsSD hTied N T nB pMin n0 := by
          rw [epsBeta_add_lambda_mul_epsItemA_eq_epsSD]

end DeterministicBounds

end Papers.arxiv_2610_11007
