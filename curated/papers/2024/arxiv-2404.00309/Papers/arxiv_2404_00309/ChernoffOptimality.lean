module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Meng He, Chuan Huang, Hengtao He,
   Shenghui Song, Jun Zhang, Khaled B. Letaief, "Model-Driven Deep Learning for Distributed
   Detection with Binary Quantization", arXiv:2404.00309 (v1), https://arxiv.org/abs/2404.00309v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00309.ChernoffMoments

/-!
# Chernoff Information Bound and Global Optimality of Identical Local Quantizers

This module formalizes the Chernoff upper bound on MAP detection error probability and the global
optimality of identical local sensor quantizers from Guo et al. (`arXiv:2404.00309v1`, Section III
and Appendix A), building on the Chernoff moment and Chernoff information machinery in
`Papers.arxiv_2404_00309.ChernoffMoments`.

## Main declarations

* `Papers.arxiv_2404_00309.min_le_rpow_mul_rpow`,
  `Papers.arxiv_2404_00309.mapDetectionErrorProb_le_prior_mul_chernoffMoment`,
  `Papers.arxiv_2404_00309.mapDetectionErrorProb_le_chernoffMoment`,
  `Papers.arxiv_2404_00309.neg_div_log_mapDetectionErrorProb_ge_avgChernoffInfReal`,
  `Papers.arxiv_2404_00309.mapDetectionErrorProb_le_exp_neg_chernoffInfReal`: repaired
  Chernoff upper bound on MAP detection error probability (MAPDEP).
* `Papers.arxiv_2404_00309.neg_log_hellingerIntegral_pi`,
  `Papers.arxiv_2404_00309.avgChernoffInf_jointQuantizedLaw_le_mean`,
  `Papers.arxiv_2404_00309.avgChernoffInf_jointQuantizedLaw_const`,
  `Papers.arxiv_2404_00309.avgChernoffInfReal_jointQuantizedLaw_const`,
  `Papers.arxiv_2404_00309.exists_identical_quantizer_ge_chernoffInf`,
  `Papers.arxiv_2404_00309.iSup_avgChernoffInf_eq_single`,
  `Papers.arxiv_2404_00309.identical_quantizer_global_opt_chernoff`: proof that deploying an
  identical local quantizer across all $K \ge 1$ sensors maximizes average joint Chernoff
  information over all tuples of Markov quantizer kernels.
* `Papers.arxiv_2404_00309.exists_chernoffOptimality_witness`: concrete non-vacuity witness on a
  two-sensor binary quantization network.

## Source correspondence

* `\label{lem:glob_opt_identical_quantizer}`, `\label{eq:max_Chernoff}`:
  `avgChernoffInf_jointQuantizedLaw_const`, `avgChernoffInfReal_jointQuantizedLaw_const`,
  `exists_identical_quantizer_ge_chernoffInf`, `iSup_avgChernoffInf_eq_single`,
  `identical_quantizer_global_opt_chernoff`.
* `\label{append:proof_identical_quantizer}`,
  `\label{eq:Chernoff_Bound}`–`\label{eq:Chernoff_Info_New}`:
  `min_le_rpow_mul_rpow`, `mapDetectionErrorProb_le_chernoffMoment`,
  `neg_div_log_mapDetectionErrorProb_ge_avgChernoffInfReal`,
  `mapDetectionErrorProb_le_exp_neg_chernoffInfReal`,
  `avgChernoffInf_jointQuantizedLaw_le_mean`.

## Formalization notes

* In Appendix A (`\label{eq:Chernoff_Bound}`–`\label{eq:Chernoff_info_def}`), the source defines
  $C(H, \mathbf{u}) = -\frac{1}{K} \log P_E(H, \mathbf{u})$ and writes the Chernoff bound
  inequalities in the reversed direction ($\le$ instead of $\ge$ after applying $-\frac{1}{K}\log$
  to $\min\{x,y\} \le x^\alpha y^{1-\alpha}$). Here `avgChernoffInf` is defined via
  `InformationTheory.hellingerIntegral` in `ChernoffMoments` and proved to lower-bound
  $-\frac{1}{K} \log P_E(H, \mathbf{u})$
  (`neg_div_log_mapDetectionErrorProb_ge_avgChernoffInfReal`). See
  `Papers/arxiv_2404_00309/README.md` for details.
-/

@[expose] public section

namespace Papers.arxiv_2404_00309

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

/-! ### Repaired Chernoff upper bound on MAP detection error probability -/

section ChernoffUpperBound

/-- Pointwise Chernoff inequality: for $a, b \ge 0$ and $\alpha \in [0, 1]$,
$\min(a, b) \le a^\alpha b^{1-\alpha}$. -/
theorem min_le_rpow_mul_rpow {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    min a b ≤ a ^ α * b ^ (1 - α) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [min_eq_left hb, mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hb _)]
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp [min_eq_right ha_pos.le,
      mul_nonneg (Real.rpow_nonneg ha_pos.le _) (Real.rpow_nonneg le_rfl _)]
  have hm_pos : 0 < min a b := lt_min ha_pos hb_pos
  calc
    min a b = (min a b) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ = (min a b) ^ (α + (1 - α)) := by rw [add_sub_cancel]
    _ = (min a b) ^ α * (min a b) ^ (1 - α) := Real.rpow_add hm_pos α (1 - α)
    _ ≤ a ^ α * b ^ (1 - α) :=
        mul_le_mul (Real.rpow_le_rpow hm_pos.le (min_le_left a b) hα.1)
          (Real.rpow_le_rpow hm_pos.le (min_le_right a b) (sub_nonneg.2 hα.2))
          (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg ha_pos.le _)

/-- Prior-weighted Chernoff upper bound on MAP detection error probability:
$P_E(H, \mathbf{u}) \le \pi_0^\alpha \pi_1^{1-\alpha} M_\alpha(P_0, P_1)$ for all
$\alpha \in [0, 1]$. -/
theorem mapDetectionErrorProb_le_prior_mul_chernoffMoment {U : Type*} [Fintype U]
    [MeasurableSpace U] (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    mapDetectionErrorProb π P ≤
      priorProb π 0 ^ α * priorProb π 1 ^ (1 - α) * chernoffMoment α (P 0) (P 1) := by
  rw [mapDetectionErrorProb_def, chernoffMoment_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hmin := min_le_rpow_mul_rpow
    (mul_nonneg (priorProb_nonneg π 0) (measureReal_nonneg (μ := P 0) (s := {u})))
    (mul_nonneg (priorProb_nonneg π 1) (measureReal_nonneg (μ := P 1) (s := {u}))) hα
  rw [Real.mul_rpow (priorProb_nonneg π 0) measureReal_nonneg,
    Real.mul_rpow (priorProb_nonneg π 1) measureReal_nonneg] at hmin
  refine hmin.trans_eq ?_
  ring

/-- Prior-free Chernoff upper bound on MAP detection error probability:
$P_E(H, \mathbf{u}) \le M_\alpha(P_0, P_1)$ for all $\alpha \in [0, 1]$. -/
theorem mapDetectionErrorProb_le_chernoffMoment {U : Type*} [Fintype U]
    [MeasurableSpace U] (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    mapDetectionErrorProb π P ≤ chernoffMoment α (P 0) (P 1) := by
  have h0 : priorProb π 0 ^ α ≤ 1 :=
    Real.rpow_le_one (priorProb_nonneg π 0) (priorProb_le_one π 0) hα.1
  have h1 : priorProb π 1 ^ (1 - α) ≤ 1 :=
    Real.rpow_le_one (priorProb_nonneg π 1) (priorProb_le_one π 1) (sub_nonneg.2 hα.2)
  have h01 : priorProb π 0 ^ α * priorProb π 1 ^ (1 - α) ≤ 1 := by
    nlinarith [Real.rpow_nonneg (priorProb_nonneg π 0) α,
      Real.rpow_nonneg (priorProb_nonneg π 1) (1 - α)]
  calc
    mapDetectionErrorProb π P
      ≤ priorProb π 0 ^ α * priorProb π 1 ^ (1 - α) * chernoffMoment α (P 0) (P 1) :=
        mapDetectionErrorProb_le_prior_mul_chernoffMoment π P hα
    _ ≤ 1 * chernoffMoment α (P 0) (P 1) :=
        mul_le_mul_of_nonneg_right h01 (chernoffMoment_nonneg α (P 0) (P 1))
    _ = chernoffMoment α (P 0) (P 1) := one_mul _

/-- Repaired Chernoff exponential error exponent bound: when $P_E(H, \mathbf{u}) > 0$,
$$\bar{C}_{K,\mathbb{R}}(P) \le -\frac{1}{K} \log P_E(H, \mathbf{u}).$$ -/
theorem neg_div_log_mapDetectionErrorProb_ge_avgChernoffInfReal {K L : ℕ} [NeZero K]
    (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure (Fin K → Fin L))
    (hpos : 0 < mapDetectionErrorProb π P) :
    avgChernoffInfReal K P ≤ -(1 / (K : ℝ)) * Real.log (mapDetectionErrorProb π P) := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
  have hne :
      ((fun α : ℝ ↦ Real.log (chernoffMoment α (P 0) (P 1))) '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hle_inf : Real.log (mapDetectionErrorProb π P) ≤
      sInf ((fun α : ℝ ↦ Real.log (chernoffMoment α (P 0) (P 1))) '' Set.Icc (0 : ℝ) 1) := by
    refine le_csInf hne ?_
    rintro _ ⟨α, hα, rfl⟩
    exact Real.log_le_log hpos (mapDetectionErrorProb_le_chernoffMoment π P hα)
  rw [avgChernoffInfReal_def, chernoffInfReal_def]
  calc
    - sInf ((fun α : ℝ ↦ Real.log (chernoffMoment α (P 0) (P 1))) '' Set.Icc (0 : ℝ) 1) / (K : ℝ)
      ≤ (- Real.log (mapDetectionErrorProb π P)) / (K : ℝ) :=
        div_le_div_of_nonneg_right (neg_le_neg hle_inf) hK.le
    _ = -(1 / (K : ℝ)) * Real.log (mapDetectionErrorProb π P) := by ring

/-- Exponential upper bound on MAP detection error probability in terms of average Chernoff
information: when $P_E(H, \mathbf{u}) > 0$,
$P_E(H, \mathbf{u}) \le \exp(-K \bar{C}_{K,\mathbb{R}}(P))$. -/
theorem mapDetectionErrorProb_le_exp_neg_chernoffInfReal {K L : ℕ} [NeZero K]
    (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure (Fin K → Fin L))
    (hpos : 0 < mapDetectionErrorProb π P) :
    mapDetectionErrorProb π P ≤ Real.exp (-(K : ℝ) * avgChernoffInfReal K P) := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
  have hexp := neg_div_log_mapDetectionErrorProb_ge_avgChernoffInfReal π P hpos
  have hlog : Real.log (mapDetectionErrorProb π P) ≤ -(K : ℝ) * avgChernoffInfReal K P := by
    have hmul := mul_le_mul_of_nonneg_left hexp hK.le
    have hsimp : (K : ℝ) * (-(1 / (K : ℝ)) * Real.log (mapDetectionErrorProb π P)) =
        - Real.log (mapDetectionErrorProb π P) := by
      field_simp [hK.ne']
    linarith
  exact (Real.log_le_iff_le_exp hpos).1 hlog

/-- Positivity of MAP detection error probability implies overlapping support of $P_0$ and $P_1$. -/
theorem exists_pos_measureReal_of_pos_mapDetectionErrorProb {U : Type*} [Fintype U]
    [MeasurableSpace U] (π : ProbabilityMeasure (Fin 2)) (P : Fin 2 → Measure U)
    (hpos : 0 < mapDetectionErrorProb π P) :
    ∃ u : U, 0 < (P 0).real {u} ∧ 0 < (P 1).real {u} := by
  by_contra hnot
  push Not at hnot
  have hzero : mapDetectionErrorProb π P = 0 := by
    rw [mapDetectionErrorProb_def]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rcases le_or_gt ((P 0).real {u}) 0 with h0 | h0
    · have h0' : (P 0).real {u} = 0 := le_antisymm h0 measureReal_nonneg
      simp [h0', min_eq_left (mul_nonneg (priorProb_nonneg π 1) measureReal_nonneg)]
    · have h1' : (P 1).real {u} = 0 := le_antisymm (hnot u h0) measureReal_nonneg
      simp [h1', min_eq_right (mul_nonneg (priorProb_nonneg π 0) measureReal_nonneg)]
  exact hpos.ne' hzero

end ChernoffUpperBound

/-! ### Global optimality of identical local quantizers -/

section IdenticalQuantizerOptimality

/-- Additive decomposition of the negative log-Hellinger integral across product probability
measures on $\mathrm{Fin}\ K \to \mathrm{Fin}\ L$ for $\alpha \in (0, 1)$. -/
theorem neg_log_hellingerIntegral_pi {K L : ℕ} (μ₀ μ₁ : Fin K → Measure (Fin L))
    [∀ k, IsProbabilityMeasure (μ₀ k)] [∀ k, IsProbabilityMeasure (μ₁ k)]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (-ENNReal.log
        (InformationTheory.hellingerIntegral α (Measure.pi μ₀) (Measure.pi μ₁))).toENNReal =
      ∑ k : Fin K,
        (-ENNReal.log (InformationTheory.hellingerIntegral α (μ₀ k) (μ₁ k))).toENNReal := by
  let c : Fin K → ℝ := fun k ↦ chernoffMoment α (μ₀ k) (μ₁ k)
  have hc_nonneg : ∀ k, 0 ≤ c k := fun k ↦ chernoffMoment_nonneg α (μ₀ k) (μ₁ k)
  have hc_le_one : ∀ k, c k ≤ 1 := fun k ↦ chernoffMoment_le_one (μ₀ k) (μ₁ k) ⟨hα₀.le, hα₁.le⟩
  rw [← chernoffMoment_eq_hellingerIntegral (Measure.pi μ₀) (Measure.pi μ₁) hα₀ hα₁,
    chernoffMoment_pi]
  simp_rw [← fun k ↦ chernoffMoment_eq_hellingerIntegral (μ₀ k) (μ₁ k) hα₀ hα₁]
  by_cases hpos : ∀ k : Fin K, 0 < c k
  · have hprod_pos : 0 < ∏ k : Fin K, c k := Finset.prod_pos fun k _ ↦ hpos k
    rw [neg_log_ofReal_toENNReal hprod_pos,
      Real.log_prod fun k _ ↦ (hpos k).ne', ← Finset.sum_neg_distrib,
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        neg_nonneg.2 (Real.log_nonpos (hc_nonneg k) (hc_le_one k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (neg_log_ofReal_toENNReal (hpos k)).symm
  · push Not at hpos
    obtain ⟨k₀, hk₀⟩ := hpos
    have hk₀_eq : c k₀ = 0 := le_antisymm hk₀ (hc_nonneg k₀)
    have hprod_eq : ∏ k : Fin K, c k = 0 := Finset.prod_eq_zero (Finset.mem_univ k₀) hk₀_eq
    have hlhs : (-ENNReal.log (ENNReal.ofReal (∏ k : Fin K, c k))).toENNReal = ⊤ := by
      simp [hprod_eq]
    have hrhs_k₀ : (-ENNReal.log (ENNReal.ofReal (c k₀))).toENNReal = ⊤ := by
      simp [hk₀_eq]
    have hrhs : ∑ k : Fin K, (-ENNReal.log (ENNReal.ofReal (c k))).toENNReal = ⊤ :=
      eq_top_iff.2 (hrhs_k₀ ▸ Finset.single_le_sum
        (f := fun k : Fin K ↦ (-ENNReal.log (ENNReal.ofReal (c k))).toENNReal)
        (fun _ _ ↦ zero_le) (Finset.mem_univ k₀))
    exact hlhs.trans hrhs.symm

private lemma avgChernoffInf_one_jointQuantizedLaw {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ₁ : Kernel Ω (Fin L)) [IsMarkovKernel κ₁] :
    avgChernoffInf 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ₁)) =
      ⨆ α : Set.Ioo (0 : ℝ) 1,
        (-ENNReal.log (InformationTheory.hellingerIntegral (α : ℝ)
          (sensorQuantizedLaw obsLaw κ₁ 0) (sensorQuantizedLaw obsLaw κ₁ 1))).toENNReal := by
  rw [avgChernoffInf_one_def, jointQuantizedLaw_def, jointQuantizedLaw_def]
  refine iSup_congr fun α ↦ ?_
  rw [neg_log_hellingerIntegral_pi _ _ α.2.1 α.2.2, Finset.sum_const, Finset.card_fin,
    one_nsmul]

/-- For any $K \ge 1$ and any tuple of local quantizer Markov kernels $\kappa_1, \dots, \kappa_K$,
the average joint Chernoff information is bounded above by the arithmetic mean of the single-sensor
Chernoff informations:
$$\bar{C}_K(p(\cdot \mid H)) \le
  \frac{1}{K} \sum_{k=1}^K C(p_k(\cdot \mid H_0), p_k(\cdot \mid H_1)).$$ -/
theorem avgChernoffInf_jointQuantizedLaw_le_mean {Ω : Type*} [MeasurableSpace Ω] {K L : ℕ}
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Fin K → Kernel Ω (Fin L))
    [∀ k, IsMarkovKernel (κ k)] :
    avgChernoffInf K (jointQuantizedLaw obsLaw κ) ≤
      (∑ k : Fin K, avgChernoffInf 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ k))) /
        (K : ℝ≥0∞) := by
  rw [avgChernoffInf_def]
  refine ENNReal.div_le_div_right ?_ (K : ℝ≥0∞)
  rw [jointQuantizedLaw_def, jointQuantizedLaw_def]
  refine iSup_le fun α ↦ ?_
  rw [neg_log_hellingerIntegral_pi _ _ α.2.1 α.2.2]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [avgChernoffInf_one_jointQuantizedLaw]
  exact le_iSup
    (fun β : Set.Ioo (0 : ℝ) 1 ↦ (-ENNReal.log (InformationTheory.hellingerIntegral (β : ℝ)
      (sensorQuantizedLaw obsLaw (κ k) 0) (sensorQuantizedLaw obsLaw (κ k) 1))).toENNReal) α

/-- When all $K \ge 1$ sensors employ an identical local quantizer Markov kernel $\kappa_1$, the
average joint Chernoff information equals the single-sensor Chernoff information:
$$\bar{C}_K\bigl(p_{\mathrm{const}(\kappa_1)}(\cdot \mid H)\bigr) =
  C(p_{\kappa_1}(\cdot \mid H_0), p_{\kappa_1}(\cdot \mid H_1)).$$ -/
theorem avgChernoffInf_jointQuantizedLaw_const {Ω : Type*} [MeasurableSpace Ω] {K L : ℕ}
    [NeZero K] (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ₁ : Kernel Ω (Fin L))
    [IsMarkovKernel κ₁] :
    avgChernoffInf K (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ₁)) =
      avgChernoffInf 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ₁)) := by
  have hK0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have hKtop : (K : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top K
  rw [avgChernoffInf_def, jointQuantizedLaw_def, jointQuantizedLaw_def]
  have hsum :
      (⨆ α : Set.Ioo (0 : ℝ) 1, (-ENNReal.log (InformationTheory.hellingerIntegral (α : ℝ)
        (Measure.pi fun _ : Fin K ↦ sensorQuantizedLaw obsLaw κ₁ 0)
        (Measure.pi fun _ : Fin K ↦ sensorQuantizedLaw obsLaw κ₁ 1))).toENNReal) =
        (K : ℝ≥0∞) * avgChernoffInf 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ₁)) := by
    rw [avgChernoffInf_one_jointQuantizedLaw, ENNReal.mul_iSup]
    refine iSup_congr fun α ↦ ?_
    rw [neg_log_hellingerIntegral_pi _ _ α.2.1 α.2.2, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
  rw [hsum, mul_comm, ENNReal.mul_div_cancel_right hK0 hKtop]

/-- For any tuple of $K \ge 1$ local quantizer Markov kernels $\kappa_1, \dots, \kappa_K$, there
exists an index $k_0 \in \mathrm{Fin}\ K$ such that deploying $\kappa_{k_0}$ identically across
all $K$ sensors achieves at least as large an average Chernoff information as $\kappa$. -/
theorem exists_identical_quantizer_ge_chernoffInf {Ω : Type*} [MeasurableSpace Ω] {K L : ℕ}
    [NeZero K] (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ : Fin K → Kernel Ω (Fin L))
    [∀ k, IsMarkovKernel (κ k)] :
    ∃ k₀ : Fin K, avgChernoffInf K (jointQuantizedLaw obsLaw κ) ≤
      avgChernoffInf K (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ k₀)) := by
  let f : Fin K → ℝ≥0∞ := fun k ↦
    avgChernoffInf 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ k))
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨k₀, ?_⟩
  have hsum : ∑ k : Fin K, f k ≤ (K : ℝ≥0∞) * f k₀ := by
    calc
      ∑ k : Fin K, f k ≤ ∑ _k : Fin K, f k₀ := Finset.sum_le_sum fun k hk ↦ hk₀ k hk
      _ = (K : ℝ≥0∞) * f k₀ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hK0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have hKtop : (K : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top K
  calc
    avgChernoffInf K (jointQuantizedLaw obsLaw κ)
      ≤ (∑ k : Fin K, f k) / (K : ℝ≥0∞) := avgChernoffInf_jointQuantizedLaw_le_mean obsLaw κ
    _ ≤ ((K : ℝ≥0∞) * f k₀) / (K : ℝ≥0∞) := ENNReal.div_le_div_right hsum (K : ℝ≥0∞)
    _ = f k₀ := by rw [mul_comm, ENNReal.mul_div_cancel_right hK0 hKtop]
    _ = avgChernoffInf K (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ k₀)) :=
        (avgChernoffInf_jointQuantizedLaw_const obsLaw (κ k₀)).symm

/-- Global optimality of identical quantizers over all Markov kernel tuples: the supremum of
average joint Chernoff information over all $K$-tuples of quantizer Markov kernels equals the
single-sensor supremum over individual quantizer Markov kernels. -/
theorem iSup_avgChernoffInf_eq_single {Ω : Type*} [MeasurableSpace Ω] {K L : ℕ} [NeZero K]
    (obsLaw : Fin 2 → ProbabilityMeasure Ω) :
    (⨆ κ : {κ : Fin K → Kernel Ω (Fin L) // ∀ k, IsMarkovKernel (κ k)},
        avgChernoffInf K (jointQuantizedLaw obsLaw κ.1)) =
      ⨆ κ₁ : {κ₁ : Kernel Ω (Fin L) // IsMarkovKernel κ₁},
        avgChernoffInf 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ₁.1)) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨κ, hκ⟩ ↦ ?_
    obtain ⟨k₀, hk₀⟩ := exists_identical_quantizer_ge_chernoffInf obsLaw κ
    rw [avgChernoffInf_jointQuantizedLaw_const] at hk₀
    exact hk₀.trans (le_iSup (fun κ₁ : {κ₁ : Kernel Ω (Fin L) // IsMarkovKernel κ₁} ↦
      avgChernoffInf 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ₁.1)))
      ⟨κ k₀, hκ k₀⟩)
  · refine iSup_le fun ⟨κ₁, hκ₁⟩ ↦ ?_
    rw [← avgChernoffInf_jointQuantizedLaw_const obsLaw κ₁ (K := K)]
    exact le_iSup (fun κ : {κ : Fin K → Kernel Ω (Fin L) // ∀ k, IsMarkovKernel (κ k)} ↦
      avgChernoffInf K (jointQuantizedLaw obsLaw κ.1)) ⟨fun _ ↦ κ₁, fun _ ↦ hκ₁⟩

private lemma sInf_const_mul_of_pos {a : ℝ} (ha : 0 < a) (S : Set ℝ) :
    sInf ((a * ·) '' S) = a * sInf S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  by_cases hbdd : BddBelow S
  · refine le_antisymm ?_ ?_
    · have ha_inv : 0 < a⁻¹ := inv_pos.2 ha
      have hle : a⁻¹ * sInf ((a * ·) '' S) ≤ sInf S := by
        refine le_csInf hne fun x hx ↦ ?_
        have hbdd' : BddBelow ((a * ·) '' S) :=
          ⟨a * hbdd.some, fun _ ⟨y, hy, hy_eq⟩ ↦
            hy_eq ▸ mul_le_mul_of_nonneg_left (hbdd.some_mem hy) ha.le⟩
        have hle' := mul_le_mul_of_nonneg_left (csInf_le hbdd' ⟨x, hx, rfl⟩) ha_inv.le
        simpa [← mul_assoc, inv_mul_cancel₀ ha.ne'] using hle'
      have hmul := mul_le_mul_of_nonneg_left hle ha.le
      simpa [← mul_assoc, mul_inv_cancel₀ ha.ne'] using hmul
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd hx) ha.le
  · have hbdd' : ¬ BddBelow ((a * ·) '' S) := by
      rintro ⟨m, hm⟩
      refine hbdd ⟨a⁻¹ * m, fun x hx ↦ ?_⟩
      have hle := mul_le_mul_of_nonneg_left (hm ⟨x, hx, rfl⟩) (inv_pos.2 ha).le
      simpa [← mul_assoc, inv_mul_cancel₀ ha.ne'] using hle
    rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow hbdd', mul_zero]

/-- When all $K \ge 1$ sensors deploy an identical local quantizer Markov kernel $\kappa_1$, the
real-valued average joint Chernoff information equals the single-sensor real-valued Chernoff
information. -/
theorem avgChernoffInfReal_jointQuantizedLaw_const {Ω : Type*} [MeasurableSpace Ω] {K L : ℕ}
    [NeZero K] (obsLaw : Fin 2 → ProbabilityMeasure Ω) (κ₁ : Kernel Ω (Fin L))
    [IsMarkovKernel κ₁] :
    avgChernoffInfReal K (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ₁)) =
      chernoffInfReal (sensorQuantizedLaw obsLaw κ₁ 0) (sensorQuantizedLaw obsLaw κ₁ 1) := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
  rw [avgChernoffInfReal_def, chernoffInfReal_def, chernoffInfReal_def]
  have himg : ((fun α : ℝ ↦ Real.log (chernoffMoment α
      (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ₁) 0)
      (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ₁) 1))) '' Set.Icc (0 : ℝ) 1) =
      ((K : ℝ) * ·) '' ((fun α : ℝ ↦ Real.log (chernoffMoment α
        (sensorQuantizedLaw obsLaw κ₁ 0)
        (sensorQuantizedLaw obsLaw κ₁ 1))) '' Set.Icc (0 : ℝ) 1) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨α, hα, rfl⟩
      refine ⟨_, ⟨α, hα, rfl⟩, ?_⟩
      rw [chernoffMoment_jointQuantizedLaw, Finset.prod_const, Finset.card_fin, Real.log_pow]
    · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      refine ⟨α, hα, ?_⟩
      rw [chernoffMoment_jointQuantizedLaw, Finset.prod_const, Finset.card_fin, Real.log_pow]
  rw [himg, sInf_const_mul_of_pos hK, neg_mul_eq_mul_neg, mul_div_cancel_left₀ _ hK.ne']

/-- **Global Optimality of Identical Local Quantizers**: if a single-sensor quantizer Markov kernel
$\kappa^*$ maximizes single-sensor Chernoff information over an admissible class $Q$, then deploying
$\kappa^*$ identically across all $K \ge 1$ sensors maximizes average joint Chernoff information
over all $K$-tuples in $Q^K$; moreover, when the induced quantized laws have overlapping support
with matching null sets, the maximum real-valued average Chernoff information equals
$-\log M_{\alpha^*}(p_{\kappa^*}(\cdot \mid H_0), p_{\kappa^*}(\cdot \mid H_1))$ for some
$\alpha^* \in [0, 1]$ minimizing $\alpha \mapsto \log M_\alpha$. -/
theorem identical_quantizer_global_opt_chernoff {Ω : Type*} [MeasurableSpace Ω] {K L : ℕ}
    [NeZero K] (obsLaw : Fin 2 → ProbabilityMeasure Ω)
    (Q : Set (Kernel Ω (Fin L))) (κ_opt : Kernel Ω (Fin L)) [IsMarkovKernel κ_opt]
    (hmem : κ_opt ∈ Q)
    (hmax : ∀ κ₁ ∈ Q, IsMarkovKernel κ₁ →
      avgChernoffInf 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ₁)) ≤
        avgChernoffInf 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ_opt))) :
    (∀ k : Fin K, (fun _ : Fin K ↦ κ_opt) k ∈ Q) ∧
      (∀ κ : Fin K → Kernel Ω (Fin L), (∀ k, κ k ∈ Q) → (∀ k, IsMarkovKernel (κ k)) →
        avgChernoffInf K (jointQuantizedLaw obsLaw κ) ≤
          avgChernoffInf K (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ_opt))) ∧
      ((∃ u : Fin L,
          0 < (sensorQuantizedLaw obsLaw κ_opt 0).real {u} ∧
          0 < (sensorQuantizedLaw obsLaw κ_opt 1).real {u}) →
        (∀ u : Fin L,
          (sensorQuantizedLaw obsLaw κ_opt 0).real {u} = 0 ↔
          (sensorQuantizedLaw obsLaw κ_opt 1).real {u} = 0) →
        ∃ α_opt ∈ Set.Icc (0 : ℝ) 1,
          IsMinOn (fun α : ℝ ↦ Real.log (chernoffMoment α
            (sensorQuantizedLaw obsLaw κ_opt 0) (sensorQuantizedLaw obsLaw κ_opt 1)))
            (Set.Icc (0 : ℝ) 1) α_opt ∧
          avgChernoffInfReal K (jointQuantizedLaw obsLaw (fun _ : Fin K ↦ κ_opt)) =
            - Real.log (chernoffMoment α_opt
              (sensorQuantizedLaw obsLaw κ_opt 0) (sensorQuantizedLaw obsLaw κ_opt 1))) := by
  refine ⟨fun _ ↦ hmem, fun κ hκQ hκM ↦ ?_, fun hov hsupp ↦ ?_⟩
  · obtain ⟨k₀, hk₀⟩ := exists_identical_quantizer_ge_chernoffInf obsLaw κ
    rw [avgChernoffInf_jointQuantizedLaw_const] at hk₀
    rw [avgChernoffInf_jointQuantizedLaw_const]
    exact hk₀.trans (hmax (κ k₀) (hκQ k₀) (hκM k₀))
  · obtain ⟨α_opt, hα_mem, hα_min, heq⟩ :=
      (exists_isMinOn_chernoffMoment hov hsupp).2
    refine ⟨α_opt, hα_mem, hα_min, ?_⟩
    rw [avgChernoffInfReal_jointQuantizedLaw_const, heq]

end IdenticalQuantizerOptimality

/-! ### Non-vacuity witness -/

section Witness

/-- Non-vacuity witness on a two-sensor binary quantization network: an identical binary
quantizer achieves strictly positive finite Chernoff information attained at $\alpha^* = 1/2$,
satisfies the repaired Chernoff MAPDEP bound, and strictly outperforms a heterogeneous quantizer
tuple. -/
theorem exists_chernoffOptimality_witness :
    ∃ (π : ProbabilityMeasure (Fin 2)) (obsLaw : Fin 2 → ProbabilityMeasure (Fin 2))
      (κ_opt : Kernel (Fin 2) (Fin 2)) (κ_het : Fin 2 → Kernel (Fin 2) (Fin 2)),
      IsMarkovKernel κ_opt ∧
      (∀ k, IsMarkovKernel (κ_het k)) ∧
      0 < mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt)) ∧
      0 < avgChernoffInfReal 2 (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt)) ∧
      IsMinOn (fun α : ℝ ↦ Real.log (chernoffMoment α
        (sensorQuantizedLaw obsLaw κ_opt 0) (sensorQuantizedLaw obsLaw κ_opt 1)))
        (Set.Icc (0 : ℝ) 1) (1 / 2) ∧
      avgChernoffInfReal 2 (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt)) =
        - Real.log (Real.sqrt 3 / 2) ∧
      ENNReal.ofReal (avgChernoffInfReal 2 (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt))) =
        avgChernoffInf 2 (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt)) ∧
      avgChernoffInfReal 2 (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt)) ≤
        -(1 / (2 : ℝ)) *
          Real.log (mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt))) ∧
      avgChernoffInf 2 (jointQuantizedLaw obsLaw κ_het) <
        avgChernoffInf 2 (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt)) := by
  let p0nn : Fin 2 → ℝ≥0 := fun _ ↦ 1 / 2
  have hp0 : ∑ n : Fin 2, (p0nn n : ℝ≥0∞) = 1 := by
    rw [Fin.sum_univ_two, ← ENNReal.coe_add]
    norm_num [p0nn]
  let π : ProbabilityMeasure (Fin 2) :=
    ⟨(PMF.ofFintype (fun n ↦ (p0nn n : ℝ≥0∞)) hp0).toMeasure, inferInstance⟩
  let q0nn : Fin 2 → ℝ≥0 := fun x ↦ if x = 0 then 3 / 4 else 1 / 4
  have hq0 : ∑ x : Fin 2, (q0nn x : ℝ≥0∞) = 1 := by
    rw [Fin.sum_univ_two, ← ENNReal.coe_add]
    norm_num [q0nn]
  let q1nn : Fin 2 → ℝ≥0 := fun x ↦ if x = 0 then 1 / 4 else 3 / 4
  have hq1 : ∑ x : Fin 2, (q1nn x : ℝ≥0∞) = 1 := by
    rw [Fin.sum_univ_two, ← ENNReal.coe_add]
    norm_num [q1nn]
  let obsLaw : Fin 2 → ProbabilityMeasure (Fin 2) := fun n ↦
    if n = 0 then ⟨(PMF.ofFintype (fun x ↦ (q0nn x : ℝ≥0∞)) hq0).toMeasure, inferInstance⟩
    else ⟨(PMF.ofFintype (fun x ↦ (q1nn x : ℝ≥0∞)) hq1).toMeasure, inferInstance⟩
  let κ_opt : Kernel (Fin 2) (Fin 2) := Kernel.id
  let κ_het : Fin 2 → Kernel (Fin 2) (Fin 2) := fun k ↦
    if k = 0 then Kernel.id else Kernel.const (Fin 2) (Measure.dirac 0)
  have hκ_opt : IsMarkovKernel κ_opt := inferInstance
  have hκ_het : ∀ k, IsMarkovKernel (κ_het k) := fun k ↦ by
    by_cases hk : k = 0
    · simp only [κ_het, hk, ↓reduceIte]; infer_instance
    · simp only [κ_het, hk, ↓reduceIte]; infer_instance
  have hπ0 : priorProb π 0 = 1 / 2 := by
    rw [priorProb_def, measureReal_def]; simp [π, p0nn]
  have hπ1 : priorProb π 1 = 1 / 2 := by
    rw [priorProb_def, measureReal_def]; simp [π, p0nn]
  have hs00 : (sensorQuantizedLaw obsLaw κ_opt 0).real {0} = 3 / 4 := by
    rw [sensorQuantizedLaw_def]; simp [κ_opt, obsLaw, measureReal_def, q0nn]
  have hs01 : (sensorQuantizedLaw obsLaw κ_opt 0).real {1} = 1 / 4 := by
    rw [sensorQuantizedLaw_def]; simp [κ_opt, obsLaw, measureReal_def, q0nn]
  have hs10 : (sensorQuantizedLaw obsLaw κ_opt 1).real {0} = 1 / 4 := by
    rw [sensorQuantizedLaw_def]; simp [κ_opt, obsLaw, measureReal_def, q1nn]
  have hs11 : (sensorQuantizedLaw obsLaw κ_opt 1).real {1} = 3 / 4 := by
    rw [sensorQuantizedLaw_def]; simp [κ_opt, obsLaw, measureReal_def, q1nn]
  have hmap :
      mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt)) = 1 / 4 := by
    rw [mapDetectionErrorProb_def]
    refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin 2))
      (fun u : Fin 2 → Fin 2 ↦
        min (priorProb π 0 * (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt) 0).real {u})
          (priorProb π 1 * (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt) 1).real {u}))
      (fun x : Fin 2 × Fin 2 ↦
        min (1 / 2 * ((sensorQuantizedLaw obsLaw κ_opt 0).real {x.1} *
            (sensorQuantizedLaw obsLaw κ_opt 0).real {x.2}))
          (1 / 2 * ((sensorQuantizedLaw obsLaw κ_opt 1).real {x.1} *
            (sensorQuantizedLaw obsLaw κ_opt 1).real {x.2})))
      (fun u ↦ ?_)).trans ?_
    · simp only [jointQuantizedProb_eq_prod, Fin.prod_univ_two, hπ0, hπ1, finTwoArrowEquiv]
      rfl
    · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hs00, hs01, hs10, hs11]
      norm_num
  have hmom_eval : ∀ α : ℝ,
      chernoffMoment α (sensorQuantizedLaw obsLaw κ_opt 0) (sensorQuantizedLaw obsLaw κ_opt 1) =
        (3 / 4 : ℝ) ^ α * (1 / 4 : ℝ) ^ (1 - α) + (1 / 4 : ℝ) ^ α * (3 / 4 : ℝ) ^ (1 - α) := by
    intro α
    rw [chernoffMoment_def, Fin.sum_univ_two, hs00, hs01, hs10, hs11]
  have hmom_half :
      chernoffMoment (1 / 2) (sensorQuantizedLaw obsLaw κ_opt 0)
        (sensorQuantizedLaw obsLaw κ_opt 1) = Real.sqrt 3 / 2 := by
    rw [hmom_eval]
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h12, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have h34 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h34, h14]
    ring
  have hmom_ge : ∀ α : ℝ,
      Real.sqrt 3 / 2 ≤ chernoffMoment α (sensorQuantizedLaw obsLaw κ_opt 0)
        (sensorQuantizedLaw obsLaw κ_opt 1) := by
    intro α
    rw [hmom_eval]
    set x : ℝ := (3 / 4 : ℝ) ^ α * (1 / 4 : ℝ) ^ (1 - α)
    set y : ℝ := (1 / 4 : ℝ) ^ α * (3 / 4 : ℝ) ^ (1 - α)
    have hx : 0 ≤ x :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
    have hy : 0 ≤ y :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
    have hxy : x * y = 3 / 16 := by
      calc
        x * y = ((3 / 4 : ℝ) ^ α * (3 / 4 : ℝ) ^ (1 - α)) *
            ((1 / 4 : ℝ) ^ (1 - α) * (1 / 4 : ℝ) ^ α) := by ring
        _ = (3 / 4 : ℝ) ^ (α + (1 - α)) * (1 / 4 : ℝ) ^ ((1 - α) + α) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        _ = 3 / 16 := by norm_num
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ (x + y) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [sq_nonneg (x - y)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg hx hy) hsq
  have hsqrt_pos : 0 < Real.sqrt 3 / 2 := by positivity
  have hsqrt_lt_one : Real.sqrt 3 / 2 < 1 := by
    have hlt : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hmin_half : IsMinOn (fun α : ℝ ↦ Real.log (chernoffMoment α
      (sensorQuantizedLaw obsLaw κ_opt 0) (sensorQuantizedLaw obsLaw κ_opt 1)))
      (Set.Icc (0 : ℝ) 1) (1 / 2) := by
    intro α _
    dsimp only
    rw [hmom_half]
    exact Real.log_le_log hsqrt_pos (hmom_ge α)
  have hreal_eq :
      avgChernoffInfReal 2 (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt)) =
        - Real.log (Real.sqrt 3 / 2) := by
    rw [avgChernoffInfReal_jointQuantizedLaw_const, chernoffInfReal_def]
    have hinf : sInf ((fun α : ℝ ↦ Real.log (chernoffMoment α
        (sensorQuantizedLaw obsLaw κ_opt 0) (sensorQuantizedLaw obsLaw κ_opt 1))) ''
        Set.Icc (0 : ℝ) 1) = Real.log (Real.sqrt 3 / 2) := by
      refine le_antisymm ?_ ?_
      · have hbdd : BddBelow ((fun α : ℝ ↦ Real.log (chernoffMoment α
            (sensorQuantizedLaw obsLaw κ_opt 0) (sensorQuantizedLaw obsLaw κ_opt 1))) ''
            Set.Icc (0 : ℝ) 1) :=
          ⟨Real.log (Real.sqrt 3 / 2), fun _ ⟨α, _, hα⟩ ↦
            hα ▸ Real.log_le_log hsqrt_pos (hmom_ge α)⟩
        refine (csInf_le hbdd ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩)
        dsimp only
        rw [hmom_half]
      · refine le_csInf ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
        rintro _ ⟨α, _, rfl⟩
        exact Real.log_le_log hsqrt_pos (hmom_ge α)
    rw [hinf]
  have hreal_pos : 0 < avgChernoffInfReal 2 (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt)) := by
    rw [hreal_eq, neg_pos]
    exact Real.log_neg hsqrt_pos hsqrt_lt_one
  have hov2 : ∃ u : Fin 2 → Fin 2,
      0 < (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt) 0).real {u} ∧
      0 < (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt) 1).real {u} :=
    ⟨fun _ ↦ 0, by rw [jointQuantizedProb_eq_prod, Fin.prod_univ_two, hs00]; norm_num,
      by rw [jointQuantizedProb_eq_prod, Fin.prod_univ_two, hs10]; norm_num⟩
  have hbridge :
      ENNReal.ofReal (avgChernoffInfReal 2 (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt))) =
        avgChernoffInf 2 (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt)) :=
    ofReal_avgChernoffInfReal_eq_avgChernoffInf _ hov2
  have hmap_pos :
      0 < mapDetectionErrorProb π (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt)) := by
    rw [hmap]; norm_num
  have hhet_lt :
      avgChernoffInf 2 (jointQuantizedLaw obsLaw κ_het) <
        avgChernoffInf 2 (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt)) := by
    let C₁ := avgChernoffInf 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ_opt))
    have hC₁_eq : C₁ = avgChernoffInf 2 (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt)) :=
      (avgChernoffInf_jointQuantizedLaw_const obsLaw κ_opt).symm
    have hC₁_pos : C₁ ≠ 0 := by
      rw [hC₁_eq, ← hbridge]
      exact (ENNReal.ofReal_pos.2 hreal_pos).ne'
    have hC₁_top : C₁ ≠ ∞ := by
      rw [hC₁_eq, ← hbridge]
      exact ENNReal.ofReal_ne_top
    have hk0_eq :
        avgChernoffInf 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ_het 0)) = C₁ := by
      have hk0 : κ_het 0 = κ_opt := rfl
      rw [hk0]
    have hk1_eq :
        avgChernoffInf 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ_het 1)) = 0 := by
      have h0 : jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ_het 1) 0 =
          Measure.pi (fun _ : Fin 1 ↦ Measure.dirac 0) := by
        rw [jointQuantizedLaw_def]
        congr 1
        funext _
        rw [sensorQuantizedLaw_def]
        simp [κ_het]
      have h1 : jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ_het 1) 1 =
          Measure.pi (fun _ : Fin 1 ↦ Measure.dirac 0) := by
        rw [jointQuantizedLaw_def]
        congr 1
        funext _
        rw [sensorQuantizedLaw_def]
        simp [κ_het]
      have hfun : jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ_het 1) =
          fun _ ↦ Measure.pi (fun _ : Fin 1 ↦ Measure.dirac 0) := by
        funext n
        fin_cases n
        · exact h0
        · exact h1
      rw [hfun]
      exact avgChernoffInf_self 1 (Measure.pi fun _ : Fin 1 ↦ Measure.dirac 0)
    calc
      avgChernoffInf 2 (jointQuantizedLaw obsLaw κ_het)
        ≤ (∑ k : Fin 2,
            avgChernoffInf 1 (jointQuantizedLaw obsLaw (fun _ : Fin 1 ↦ κ_het k))) /
              (2 : ℝ≥0∞) :=
          avgChernoffInf_jointQuantizedLaw_le_mean obsLaw κ_het
      _ = C₁ / 2 := by
          rw [Fin.sum_univ_two, hk0_eq, hk1_eq, add_zero]
      _ < C₁ := ENNReal.half_lt_self hC₁_pos hC₁_top
      _ = avgChernoffInf 2 (jointQuantizedLaw obsLaw (fun _ : Fin 2 ↦ κ_opt)) := hC₁_eq
  exact ⟨π, obsLaw, κ_opt, κ_het, hκ_opt, hκ_het, hmap_pos, hreal_pos, hmin_half, hreal_eq,
    hbridge, neg_div_log_mapDetectionErrorProb_ge_avgChernoffInfReal π _ hmap_pos, hhet_lt⟩

end Witness

end Papers.arxiv_2404_00309
