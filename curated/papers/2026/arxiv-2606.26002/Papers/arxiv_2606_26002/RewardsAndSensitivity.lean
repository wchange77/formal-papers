module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamar Hibatallah Baghdadi, Kawther Guoual
   Belhamidi, Sara Belhadj, Aissa Boulmerka, Nadir Farhi, "Hierarchical Reinforcement Learning
   for Neural Network Compression (HiReLC): Pruning and Quantization", arXiv:2606.26002 (v1),
   https://arxiv.org/abs/2606.26002v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2606_26002.MDPDefs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HiReLC Reward Scale Compatibility, Fisher Sensitivity Penalty, and DeiT-Small Instance

This module proves the reward-scale compatibility bounds, Fisher sensitivity normalization
properties, sensitivity-penalty range/monotonicity/derivative/least-upper-bound theorems,
high-level tier and reward properties, surrogate and logit-MSE zero characterizations,
active-loop best-accuracy tracking invariants, and an intended-domain 12-block DeiT-Small joint
compression instance for `arXiv:2606.26002v1` (*Hierarchical Reinforcement Learning for Neural
Network Compression (HiReLC): Pruning and Quantization*), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_26002.accuracyReward_mem_Icc`, `antitone_accuracyReward`,
  `compressionReward_mem_Ico`, `budgetReward_mem_Ioc`, `stabilityReward_nonpos`,
  `stabilityReward_eq_zero_iff`, `llaReward_le_scale_bound`, `llaPenalty_lt_scale_bound`:
  low-level reward component ranges, monotonicity, and total reward/penalty scale bounds.
* `Papers.arxiv_2606_26002.blockSensitivityScore_mem_Icc`,
  `exists_blockSensitivityScore_eq_one`, `blockRetainedFraction_mem_Ioc`,
  `sensitivityPenalty_mem_Ico`, `sensitivityPenalty_mono_joint`,
  `proposition_sensitivityPenalty_fisher_and_block`, `hasDerivAt_sensitivityPenalty_sens`,
  `hasDerivAt_sensitivityPenalty_comp`, `sensitivityPenalty_eq_zero_iff`,
  `isLUB_sensitivityPenalty`: Fisher sensitivity normalization and sensitivity-penalty analysis.
* `Papers.arxiv_2606_26002.antitone_hlaTierTarget`, `hlaTierTarget_le_adjustHLATier_of_gt`,
  `hlaBalanceReward_nonpos`, `hlaSensitivityReward_nonneg`, `hlaGlobalReward_eq_zero_iff`,
  `logitMSE_eq_zero_iff`, `surrogateLoss_eq_zero_iff`, `trackBestAccuracy`: high-level controller
  rewards, surrogate/logit-MSE proxies, and active-loop best-checkpoint tracking.
* `Papers.arxiv_2606_26002.deitSmallArchitecture`, `exists_deitSmall_joint_hirelc_instance`:
  12-block, 48-kernel DeiT-Small architecture and joint compression/sensitivity witness.

## Source correspondence

* Section 3.1.3 (`sec:mdp`, `eq:lla_reward`, `eq:psens`, `eq:hla_reward`, `eq:rdyn`):
  `main.tex:517-646`.
* Section 3.3 (`eq:fisher`, `eq:sensitivity_score`): `main.tex:668-695`.
* Section 3.6 (`sec:surrogate`, `eq:logit_mse`, `eq:surrogate_loss`): `main.tex:906-973`.
* Section 4 (`sec:exp_descriptions`, Experiment 1 DeiT-Small): `main.tex:1031-1033`.
* Appendix A.1 (`Reward Component Scale Compatibility`): `main.tex:1413-1483`.
* Appendix A.2 (`Bounds and Monotonicity of the Sensitivity Penalty`, Proposition 1):
  `main.tex:1485-1530`.
* Appendix C (`alg:hirelc`, Phase 2 best-checkpoint tracking): `main.tex:1679-1745`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_26002

/-! ### Low-Level Reward Component Scale Compatibility -/

/-- Below a one-percentage-point accuracy drop, `accuracyReward` evaluates to `100`. -/
theorem accuracyReward_of_lt_one {dropEst : ℝ} (h : dropEst < 1) :
    accuracyReward dropEst = 100 := by simp [h]

/-- At a one-percentage-point accuracy drop, `accuracyReward` evaluates to `95`. -/
theorem accuracyReward_one : accuracyReward 1 = 95 := by
  rw [accuracyReward_apply]; norm_num

/-- At a two-percentage-point accuracy drop, `accuracyReward` evaluates to `85`. -/
theorem accuracyReward_two : accuracyReward 2 = 85 := by
  rw [accuracyReward_apply]; norm_num

/-- At a three-percentage-point accuracy drop, `accuracyReward` evaluates to `70`. -/
theorem accuracyReward_three : accuracyReward 3 = 70 := by
  rw [accuracyReward_apply]; norm_num

/-- Once estimated accuracy drop reaches `10` percentage points, `accuracyReward` hits `0`. -/
theorem accuracyReward_eq_zero_of_ge_ten {dropEst : ℝ} (h : 10 ≤ dropEst) :
    accuracyReward dropEst = 0 := by
  rw [accuracyReward_apply]
  split_ifs <;> first | linarith | exact max_eq_left (by linarith)

/-- The piecewise-linear accuracy-retention reward always lies in `[0, 100]`. -/
theorem accuracyReward_mem_Icc (dropEst : ℝ) :
    0 ≤ accuracyReward dropEst ∧ accuracyReward dropEst ≤ 100 := by
  rw [accuracyReward_apply]
  split_ifs
  · norm_num
  · constructor <;> linarith
  · constructor <;> linarith
  · exact ⟨le_max_left 0 _, max_le (by norm_num) (by linarith)⟩

/-- `accuracyReward` is globally non-increasing across all linear pieces and breakpoints. -/
theorem antitone_accuracyReward : Antitone accuracyReward := by
  intro x y hxy
  rw [accuracyReward_apply, accuracyReward_apply]
  split_ifs <;> first
    | linarith
    | exact max_le (by linarith) (by linarith)
    | exact max_le_max_left 0 (by linarith)

/-- For any retained-size fraction $\bar{\nu}_i \in (0, 1]$, `compressionReward` lies in
`[0, 60)`. -/
theorem compressionReward_mem_Ico {νBar : ℝ} (h0 : 0 < νBar) (h1 : νBar ≤ 1) :
    0 ≤ compressionReward νBar ∧ compressionReward νBar < 60 := by
  rw [compressionReward_apply]; constructor <;> linarith

/-- `compressionReward` vanishes if and only if the retained-size fraction equals `1`. -/
theorem compressionReward_eq_zero_iff {νBar : ℝ} :
    compressionReward νBar = 0 ↔ νBar = 1 := by
  rw [compressionReward_apply]; constructor <;> intro h <;> linarith

/-- `compressionReward` is non-increasing in the retained-size fraction $\bar{\nu}_i$. -/
theorem antitone_compressionReward : Antitone compressionReward := by
  intro x y hxy; simp only [compressionReward_apply]; linarith

/-- The exponential budget-compliance reward always lies in `(0, 20]`. -/
theorem budgetReward_mem_Ioc (νBar targetR : ℝ) :
    0 < budgetReward νBar targetR ∧ budgetReward νBar targetR ≤ 20 := by
  rw [budgetReward_apply]
  refine ⟨mul_pos (by norm_num) (Real.exp_pos _), ?_⟩
  have hexp : Real.exp (-10 * |νBar - targetR|) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := abs_nonneg (νBar - targetR); linarith
  linarith

/-- `budgetReward` attains its maximum of `20` if and only if $\bar{\nu}_i = R_i$. -/
theorem budgetReward_eq_twenty_iff (νBar targetR : ℝ) :
    budgetReward νBar targetR = 20 ↔ νBar = targetR := by
  rw [budgetReward_apply]
  constructor
  · intro h
    have hexp : Real.exp (-10 * |νBar - targetR|) = 1 := by linarith
    rw [Real.exp_eq_one_iff] at hexp
    exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
  · rintro rfl; simp

/-- `budgetReward` decays strictly as the absolute target deviation $|\bar{\nu} - R|$ grows. -/
theorem budgetReward_strict_decay {ν₁ R₁ ν₂ R₂ : ℝ} (h : |ν₁ - R₁| < |ν₂ - R₂|) :
    budgetReward ν₂ R₂ < budgetReward ν₁ R₁ := by
  rw [budgetReward_apply, budgetReward_apply]
  have hexp : Real.exp (-10 * |ν₂ - R₂|) < Real.exp (-10 * |ν₁ - R₁|) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

private theorem list_sum_eq_zero_iff_of_nonneg {L : List ℝ} (hL : ∀ x ∈ L, 0 ≤ x) :
    L.sum = 0 ↔ ∀ x ∈ L, x = 0 := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha : 0 ≤ a := hL a List.mem_cons_self
    have htl_nonneg : ∀ x ∈ tl, 0 ≤ x := fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    have htl_sum : 0 ≤ tl.sum := List.sum_nonneg htl_nonneg
    simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp]
    rw [← ih htl_nonneg]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩

private theorem list_sum_eq_length_mul_of_eq {L : List ℝ} {c : ℝ}
    (hc : ∀ x ∈ L, x = c) : L.sum = (L.length : ℝ) * c := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha : a = c := hc a List.mem_cons_self
    have htl : tl.sum = (tl.length : ℝ) * c :=
      ih fun x hx ↦ hc x (List.mem_cons_of_mem a hx)
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ha, htl]; ring

/-- Population variance `windowVariance` of any finite reward window is non-negative. -/
theorem windowVariance_nonneg (H : List ℝ) : 0 ≤ windowVariance H := by
  cases H with
  | nil => simp
  | cons r rs =>
    rw [windowVariance_cons]
    refine div_nonneg (List.sum_nonneg fun y hy ↦ ?_) (Nat.cast_nonneg _)
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    exact sq_nonneg _

/-- Population standard deviation `windowStdDev` of any finite reward window is non-negative. -/
theorem windowStdDev_nonneg (H : List ℝ) : 0 ≤ windowStdDev H := by
  rw [windowStdDev_apply]; exact Real.sqrt_nonneg _

/-- The reward-stability regularizer `stabilityReward` is always non-positive. -/
theorem stabilityReward_nonpos (H : List ℝ) : stabilityReward H ≤ 0 := by
  rw [stabilityReward_apply]; have := windowStdDev_nonneg H; linarith

/-- `stabilityReward` vanishes if and only if all entries in the reward window are equal. -/
theorem stabilityReward_eq_zero_iff (H : List ℝ) :
    stabilityReward H = 0 ↔ ∀ x ∈ H, ∀ y ∈ H, x = y := by
  rw [stabilityReward_apply, mul_eq_zero]
  have hneg : (-2 : ℝ) ≠ 0 := by norm_num
  simp only [hneg, false_or, windowStdDev_apply,
    Real.sqrt_eq_zero (windowVariance_nonneg H)]
  cases H with
  | nil => simp
  | cons r rs =>
    rw [windowVariance_cons, div_eq_zero_iff]
    have hlen_pos : (0 : ℝ) < ((r :: rs).length : ℝ) := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; positivity
    have hlen_ne : ((r :: rs).length : ℝ) ≠ 0 := ne_of_gt hlen_pos
    simp only [hlen_ne, or_false]
    rw [list_sum_eq_zero_iff_of_nonneg]
    · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        sq_eq_zero_iff, sub_eq_zero]
      refine ⟨fun hEq x hx y hy ↦ by rw [hEq x hx, hEq y hy], fun hPair x hx ↦ ?_⟩
      have hAll : ∀ z ∈ r :: rs, z = r := fun z hz ↦ hPair z hz r List.mem_cons_self
      have hMean : windowMean (r :: rs) = r := by
        rw [windowMean_apply, list_sum_eq_length_mul_of_eq hAll,
          mul_div_cancel_left₀ r hlen_ne]
      rw [hAll x hx, hMean]
    · intro y hy
      rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
      exact sq_nonneg _

/-- Upper scale bound $\alpha_j \cdot 100 + \beta_j \cdot 60 + 20$ on total low-level step
reward `llaReward` for non-negative ensemble weights and valid compression state. -/
theorem llaReward_le_scale_bound {α β γ dropEst νBar targetR s : ℝ} (H : List ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hν0 : 0 < νBar)
    (hν1 : νBar ≤ 1) :
    llaReward α β γ dropEst νBar targetR s H ≤ α * 100 + β * 60 + 20 := by
  rw [llaReward_apply, sensitivityPenalty_apply]
  have h1 := mul_le_mul_of_nonneg_left (accuracyReward_mem_Icc dropEst).2 hα
  have h2 := mul_le_mul_of_nonneg_left (compressionReward_mem_Ico hν0 hν1).2.le hβ
  have hbud := (budgetReward_mem_Ioc νBar targetR).2
  have h3 := mul_nonpos_of_nonneg_of_nonpos hγ (stabilityReward_nonpos H)
  have h4 : 0 ≤ 12 * s * (1 - νBar) := mul_nonneg (by positivity) (by linarith)
  linarith

/-- Strict upper scale bound on `llaReward` whenever the compression weight $\beta_j$ is
strictly positive. -/
theorem llaReward_lt_scale_bound {α β γ dropEst νBar targetR s : ℝ} (H : List ℝ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hν0 : 0 < νBar)
    (hν1 : νBar ≤ 1) :
    llaReward α β γ dropEst νBar targetR s H < α * 100 + β * 60 + 20 := by
  rw [llaReward_apply, sensitivityPenalty_apply]
  have h1 := mul_le_mul_of_nonneg_left (accuracyReward_mem_Icc dropEst).2 hα
  have h2 := mul_lt_mul_of_pos_left (compressionReward_mem_Ico hν0 hν1).2 hβ
  have hbud := (budgetReward_mem_Ioc νBar targetR).2
  have h3 := mul_nonpos_of_nonneg_of_nonpos hγ (stabilityReward_nonpos H)
  have h4 : 0 ≤ 12 * s * (1 - νBar) := mul_nonneg (by positivity) (by linarith)
  linarith

/-! ### Fisher Sensitivity Normalization and Sensitivity-Penalty Analysis -/

/-- Empirical Fisher information of any parameter gradient vector is non-negative. -/
theorem empiricalFisher_nonneg {nSamples : ℕ} (grad : Fin nSamples → ℝ) :
    0 ≤ empiricalFisher grad := by
  rw [empiricalFisher_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Aggregate block empirical Fisher information is non-negative. -/
theorem blockFisherSum_nonneg {numParams nSamples : ℕ}
    (grad : Fin numParams → Fin nSamples → ℝ) :
    0 ≤ blockFisherSum grad := by
  rw [blockFisherSum_apply]; exact Finset.sum_nonneg fun j _ ↦ empiricalFisher_nonneg (grad j)

/-- If at least one block has positive Fisher sum, `maxBlockFisher` is strictly positive. -/
theorem maxBlockFisher_pos {N : ℕ} [NeZero N] {blockFisher : Fin N → ℝ}
    (hPos : ∃ i, 0 < blockFisher i) : 0 < maxBlockFisher blockFisher := by
  rcases hPos with ⟨i, hi⟩
  rw [maxBlockFisher_apply]
  exact lt_of_lt_of_le hi (Finset.le_sup' blockFisher (Finset.mem_univ i))

/-- Max-normalized Fisher sensitivity scores $s_i$ lie in `[0, 1]`. -/
theorem blockSensitivityScore_mem_Icc {N : ℕ} [NeZero N] {blockFisher : Fin N → ℝ}
    (hNonneg : ∀ i, 0 ≤ blockFisher i) (hPos : ∃ i, 0 < blockFisher i) (i : Fin N) :
    0 ≤ blockSensitivityScore blockFisher i ∧ blockSensitivityScore blockFisher i ≤ 1 := by
  have hMaxPos : 0 < maxBlockFisher blockFisher := maxBlockFisher_pos hPos
  rw [blockSensitivityScore_apply]
  refine ⟨div_nonneg (hNonneg i) hMaxPos.le, (div_le_one hMaxPos).mpr ?_⟩
  rw [maxBlockFisher_apply]; exact Finset.le_sup' blockFisher (Finset.mem_univ i)

/-- At least one block attains the maximum normalized sensitivity score $s_{i_{\max}} = 1$. -/
theorem exists_blockSensitivityScore_eq_one {N : ℕ} [NeZero N] {blockFisher : Fin N → ℝ}
    (hPos : ∃ i, 0 < blockFisher i) :
    ∃ iMax : Fin N, blockSensitivityScore blockFisher iMax = 1 := by
  have hMaxPos : 0 < maxBlockFisher blockFisher := maxBlockFisher_pos hPos
  obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty blockFisher
  refine ⟨iMax, ?_⟩
  rw [blockSensitivityScore_apply, maxBlockFisher_apply, hiMax]
  rw [maxBlockFisher_apply, hiMax] at hMaxPos
  exact div_self (ne_of_gt hMaxPos)

/-- Every valid kernel assignment with $1 \le b_{i,k} \le 32$ and $\rho_{i,k} \in (0, 1]$ has
retained fraction $\nu_{i,k} \in (0, 1]$. -/
theorem kernelRetainedFraction_mem_Ioc {c : KernelAssignment}
    (hb1 : 1 ≤ c.bitwidth) (hb32 : c.bitwidth ≤ 32)
    (hρ0 : 0 < c.keepRatio) (hρ1 : c.keepRatio ≤ 1) :
    0 < kernelRetainedFraction c ∧ kernelRetainedFraction c ≤ 1 := by
  rw [kernelRetainedFraction_apply]
  have hb1' : (1 : ℝ) ≤ (c.bitwidth : ℝ) := Nat.one_le_cast.mpr hb1
  have hb32' : (c.bitwidth : ℝ) ≤ 32 := by exact_mod_cast hb32
  exact ⟨mul_pos (by linarith) hρ0, by nlinarith⟩

/-- Parameter-weighted block retained-size fraction $\bar{\nu}_i$ lies in `(0, 1]` whenever all
block kernels have positive parameter counts and valid bitwidth/keep-ratio bounds. -/
theorem blockRetainedFraction_mem_Ioc {arch : BlockArchitecture} {i : Fin arch.numBlocks}
    {c : Fin (arch.numKernels i) → KernelAssignment}
    (hK : 0 < arch.numKernels i) (hP : ∀ k, 0 < arch.paramCount i k)
    (hc : ∀ k, 1 ≤ (c k).bitwidth ∧ (c k).bitwidth ≤ 32 ∧
      0 < (c k).keepRatio ∧ (c k).keepRatio ≤ 1) :
    0 < blockRetainedFraction arch i c ∧ blockRetainedFraction arch i c ≤ 1 := by
  let k₀ : Fin (arch.numKernels i) := ⟨0, hK⟩
  have hk_bounds : ∀ k, 0 < kernelRetainedFraction (c k) ∧ kernelRetainedFraction (c k) ≤ 1 :=
    fun k ↦ kernelRetainedFraction_mem_Ioc (hc k).1 (hc k).2.1 (hc k).2.2.1 (hc k).2.2.2
  have hBlockPosNat : 0 < arch.blockParamCount i := by
    rw [BlockArchitecture.blockParamCount_apply]
    exact lt_of_lt_of_le (hP k₀)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₀))
  have hBlockPos : (0 : ℝ) < (arch.blockParamCount i : ℝ) := Nat.cast_pos.mpr hBlockPosNat
  have hNumPos : 0 < ∑ k : Fin (arch.numKernels i),
      (arch.paramCount i k : ℝ) * kernelRetainedFraction (c k) :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (hP k₀)) (hk_bounds k₀).1)
      (Finset.single_le_sum (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hk_bounds k).1.le)
        (Finset.mem_univ k₀))
  have hNumLe : ∑ k : Fin (arch.numKernels i),
      (arch.paramCount i k : ℝ) * kernelRetainedFraction (c k) ≤
      (arch.blockParamCount i : ℝ) := by
    rw [BlockArchitecture.blockParamCount_apply, Nat.cast_sum]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_of_le_one_right (Nat.cast_nonneg _) (hk_bounds k).2
  rw [blockRetainedFraction_apply]
  exact ⟨div_pos hNumPos hBlockPos, (div_le_one hBlockPos).mpr hNumLe⟩

/-- For $s_i \in [0, 1]$ and $\bar{\nu}_i \in (0, 1]$, `sensitivityPenalty` lies in `[0, 12)`. -/
theorem sensitivityPenalty_mem_Ico {s νBar : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hν0 : 0 < νBar) (hν1 : νBar ≤ 1) :
    0 ≤ sensitivityPenalty s νBar ∧ sensitivityPenalty s νBar < 12 := by
  rw [sensitivityPenalty_apply]
  have h1mν : 0 ≤ 1 - νBar := by linarith
  have hle : s * (1 - νBar) ≤ 1 * (1 - νBar) := mul_le_mul_of_nonneg_right hs1 h1mν
  exact ⟨by positivity, by linarith⟩

/-- Total low-level penalty $\gamma_j |R_{\mathrm{stab}}| + P_{\mathrm{sens}}$ lies in
$[0, \gamma_j |R_{\mathrm{stab}}| + 12)$, and `llaReward` strictly exceeds the negated penalty
ceiling $-(\gamma_j |R_{\mathrm{stab}}| + 12)$. -/
theorem llaPenalty_lt_scale_bound {α β γ dropEst νBar targetR s : ℝ} (H : List ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hν0 : 0 < νBar) (hν1 : νBar ≤ 1) :
    0 ≤ γ * |stabilityReward H| + sensitivityPenalty s νBar ∧
      γ * |stabilityReward H| + sensitivityPenalty s νBar <
        γ * |stabilityReward H| + 12 ∧
      -(γ * |stabilityReward H| + 12) <
        llaReward α β γ dropEst νBar targetR s H := by
  have hps := sensitivityPenalty_mem_Ico hs0 hs1 hν0 hν1
  have habs_stab : |stabilityReward H| = -stabilityReward H :=
    abs_of_nonpos (stabilityReward_nonpos H)
  have hbud := (budgetReward_mem_Ioc νBar targetR).1
  have h1 : 0 ≤ α * accuracyReward dropEst := mul_nonneg hα (accuracyReward_mem_Icc dropEst).1
  have h2 : 0 ≤ β * compressionReward νBar :=
    mul_nonneg hβ (compressionReward_mem_Ico hν0 hν1).1
  have h3 : 0 ≤ γ * |stabilityReward H| := mul_nonneg hγ (abs_nonneg _)
  rw [llaReward_apply]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [habs_stab]; linarith

/-- `sensitivityPenalty` is jointly monotone non-decreasing in block sensitivity $s_i$ and
non-increasing in retained-size fraction $\bar{\nu}_i$. -/
theorem sensitivityPenalty_mono_joint {s₁ s₂ νBar₁ νBar₂ : ℝ}
    (hs0 : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hν : νBar₂ ≤ νBar₁) (hν1 : νBar₁ ≤ 1) :
    sensitivityPenalty s₁ νBar₁ ≤ sensitivityPenalty s₂ νBar₂ := by
  rw [sensitivityPenalty_apply, sensitivityPenalty_apply]
  have hmul : s₁ * (1 - νBar₁) ≤ s₂ * (1 - νBar₂) :=
    mul_le_mul hs (by linarith) (by linarith) (le_trans hs0 hs)
  linarith

/-- Joint monotonicity of `sensitivityPenalty` written directly in terms of compression fraction
$u_i = 1 - \bar{\nu}_i$. -/
theorem sensitivityPenalty_mono_in_compression {s₁ s₂ u₁ u₂ : ℝ}
    (hs0 : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hu0 : 0 ≤ u₁) (hu : u₁ ≤ u₂) :
    sensitivityPenalty s₁ (1 - u₁) ≤ sensitivityPenalty s₂ (1 - u₂) := by
  simp only [sensitivityPenalty_apply, sub_sub_cancel]
  have hmul : s₁ * u₁ ≤ s₂ * u₂ := mul_le_mul hs hu hu0 (le_trans hs0 hs)
  linarith

/-- End-to-end bound $P_{\mathrm{sens}}(s_i, \bar{\nu}_i) \in [0, 12)$ combining empirical
Fisher block sensitivity normalization with parameter-weighted kernel retained fractions. -/
theorem proposition_sensitivityPenalty_fisher_and_block
    {arch : BlockArchitecture} [NeZero arch.numBlocks]
    {numParams : Fin arch.numBlocks → ℕ} {nSamples : ℕ}
    (grad : ∀ i : Fin arch.numBlocks, Fin (numParams i) → Fin nSamples → ℝ)
    (hFisherPos : ∃ i : Fin arch.numBlocks, 0 < blockFisherSum (grad i))
    (i : Fin arch.numBlocks) (c : Fin (arch.numKernels i) → KernelAssignment)
    (hK : 0 < arch.numKernels i) (hP : ∀ k : Fin (arch.numKernels i), 0 < arch.paramCount i k)
    (hc : ∀ k : Fin (arch.numKernels i),
      1 ≤ (c k).bitwidth ∧ (c k).bitwidth ≤ 32 ∧
        0 < (c k).keepRatio ∧ (c k).keepRatio ≤ 1) :
    0 ≤ sensitivityPenalty
        (blockSensitivityScore (fun i' ↦ blockFisherSum (grad i')) i)
        (blockRetainedFraction arch i c) ∧
      sensitivityPenalty
        (blockSensitivityScore (fun i' ↦ blockFisherSum (grad i')) i)
        (blockRetainedFraction arch i c) < 12 := by
  have hs := blockSensitivityScore_mem_Icc
    (fun i' ↦ blockFisherSum_nonneg (grad i')) hFisherPos i
  have hν := blockRetainedFraction_mem_Ioc hK hP hc
  exact sensitivityPenalty_mem_Ico hs.1 hs.2 hν.1 hν.2

/-- Partial derivative $\partial P_{\mathrm{sens}} / \partial s_i = 12 (1 - \bar{\nu}_i)$ with
respect to block sensitivity. -/
theorem hasDerivAt_sensitivityPenalty_sens (s νBar : ℝ) :
    HasDerivAt (fun s' ↦ sensitivityPenalty s' νBar) (12 * (1 - νBar)) s := by
  have hfun : (fun s' ↦ sensitivityPenalty s' νBar) = fun s' ↦ 12 * (1 - νBar) * s' := by
    ext s'; rw [sensitivityPenalty_apply]; ring
  rw [hfun]
  simpa using (hasDerivAt_id s).const_mul (12 * (1 - νBar))

/-- Non-negativity of $\partial P_{\mathrm{sens}} / \partial s_i$ whenever $\bar{\nu}_i \le 1$. -/
theorem deriv_sensitivityPenalty_sens_nonneg (s : ℝ) {νBar : ℝ} (hν1 : νBar ≤ 1) :
    0 ≤ deriv (fun s' ↦ sensitivityPenalty s' νBar) s := by
  rw [(hasDerivAt_sensitivityPenalty_sens s νBar).deriv]; linarith

/-- Partial derivative $\partial P_{\mathrm{sens}} / \partial (1 - \bar{\nu}_i) = 12 s_i$ with
respect to block compression fraction $u_i = 1 - \bar{\nu}_i$. -/
theorem hasDerivAt_sensitivityPenalty_comp (s u : ℝ) :
    HasDerivAt (fun u' ↦ sensitivityPenalty s (1 - u')) (12 * s) u := by
  have hfun : (fun u' ↦ sensitivityPenalty s (1 - u')) = fun u' ↦ 12 * s * u' := by
    ext u'; rw [sensitivityPenalty_apply]; ring
  rw [hfun]
  simpa using (hasDerivAt_id u).const_mul (12 * s)

/-- Non-negativity of $\partial P_{\mathrm{sens}} / \partial (1 - \bar{\nu}_i)$ whenever
$s_i \ge 0$. -/
theorem deriv_sensitivityPenalty_comp_nonneg {s : ℝ} (hs0 : 0 ≤ s) (u : ℝ) :
    0 ≤ deriv (fun u' ↦ sensitivityPenalty s (1 - u')) u := by
  rw [(hasDerivAt_sensitivityPenalty_comp s u).deriv]; linarith

/-- `sensitivityPenalty` vanishes if and only if $s_i = 0$ or the block is uncompressed
($\bar{\nu}_i = 1$). -/
theorem sensitivityPenalty_eq_zero_iff {s νBar : ℝ} :
    sensitivityPenalty s νBar = 0 ↔ s = 0 ∨ νBar = 1 := by
  rw [sensitivityPenalty_apply, mul_eq_zero, mul_eq_zero, sub_eq_zero]
  have h12 : (12 : ℝ) ≠ 0 := by norm_num
  simp [h12, eq_comm]

/-- On the valid domain $s_i \ge 0$, $\bar{\nu}_i \le 1$, `sensitivityPenalty` is strictly
positive if and only if $s_i > 0$ and $\bar{\nu}_i < 1$. -/
theorem sensitivityPenalty_pos_iff {s νBar : ℝ} (hs0 : 0 ≤ s) (hν1 : νBar ≤ 1) :
    0 < sensitivityPenalty s νBar ↔ 0 < s ∧ νBar < 1 := by
  rw [sensitivityPenalty_apply]
  constructor
  · intro hpos
    by_contra hnot; push Not at hnot
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · norm_num at hpos
    · rw [le_antisymm hν1 (hnot hs_pos)] at hpos; norm_num at hpos
  · rintro ⟨hs_pos, hν_lt⟩
    have : 0 < 1 - νBar := sub_pos.mpr hν_lt
    positivity

/-- `12` is the exact least upper bound of `sensitivityPenalty s νBar` over $s \in [0, 1]$ and
$\bar{\nu} \in (0, 1]$. -/
theorem isLUB_sensitivityPenalty :
    IsLUB {y : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ νBar ∈ Set.Ioc (0 : ℝ) 1,
      y = sensitivityPenalty s νBar} 12 := by
  refine ⟨fun y ⟨s, ⟨hs0, hs1⟩, νBar, ⟨hν0, hν1⟩, hy⟩ ↦
    hy ▸ (sensitivityPenalty_mem_Ico hs0 hs1 hν0 hν1).2.le, fun b hb ↦ ?_⟩
  by_contra hlt; push Not at hlt
  let ν : ℝ := min 1 ((12 - b) / 24)
  have hν0 : 0 < ν := lt_min (by norm_num) (by linarith)
  have hν1 : ν ≤ 1 := min_le_left 1 _
  have hν_bound : ν ≤ (12 - b) / 24 := min_le_right 1 _
  have hle_b : sensitivityPenalty 1 ν ≤ b :=
    hb ⟨1, ⟨by norm_num, by norm_num⟩, ν, ⟨hν0, hν1⟩, rfl⟩
  rw [sensitivityPenalty_apply] at hle_b
  linarith

/-- Calibration benchmark: at $s_i = 1$ and $\bar{\nu}_i = R_i = 0.1$,
$P_{\mathrm{sens}} = 10.8$ while $R_{\mathrm{budget}} = 20$. -/
theorem sensitivityPenalty_remark :
    sensitivityPenalty 1 (1 / 10) = 108 / 10 ∧ budgetReward (1 / 10) (1 / 10) = 20 := by
  simp only [sensitivityPenalty_apply, budgetReward_apply, sub_self, abs_zero, mul_zero,
    Real.exp_zero]
  norm_num

/-! ### High-Level Tiers, High-Level Rewards, Surrogate Proxies, and Best-Checkpoint Tracker -/

/-- Explicit target retained-size fractions `{0.35, 0.30, 0.25, 0.20, 0.15}` of the five
high-level compression tiers. -/
theorem hlaTierTarget_values :
    hlaTierTarget 0 = 35 / 100 ∧ hlaTierTarget 1 = 30 / 100 ∧ hlaTierTarget 2 = 25 / 100 ∧
      hlaTierTarget 3 = 20 / 100 ∧ hlaTierTarget 4 = 15 / 100 := by
  simp only [hlaTierTarget_apply, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num

/-- Higher tier indices correspond to smaller target retained-size fractions (more aggressive
compression). -/
theorem antitone_hlaTierTarget : Antitone hlaTierTarget := by
  intro a b hab; simp only [hlaTierTarget_apply]
  have hval : (a.val : ℝ) ≤ (b.val : ℝ) := Nat.cast_le.mpr hab; linarith

/-- For high-sensitivity blocks ($s_i > 0.7$), `adjustHLATier` shifts to a lighter or equal
retained-size budget ($R_i$ does not decrease). -/
theorem hlaTierTarget_le_adjustHLATier_of_gt {s : ℝ} (hs : 7 / 10 < s) (ℓ : Fin 5) :
    hlaTierTarget ℓ ≤ hlaTierTarget (adjustHLATier s ℓ) := by
  apply antitone_hlaTierTarget
  simp only [adjustHLATier_apply, hs, ↓reduceIte]
  exact Fin.le_iff_val_le_val.mpr (Nat.sub_le _ _)

/-- For low-sensitivity blocks ($s_i < 0.3$), `adjustHLATier` shifts to a more aggressive or
equal compression tier ($R_i$ does not increase). -/
theorem hlaTierTarget_adjustHLATier_le_of_lt {s : ℝ} (hs : s < 3 / 10) (ℓ : Fin 5) :
    hlaTierTarget (adjustHLATier s ℓ) ≤ hlaTierTarget ℓ := by
  apply antitone_hlaTierTarget
  rw [adjustHLATier_apply]
  split_ifs
  · linarith
  · refine Fin.le_iff_val_le_val.mpr ?_; dsimp; have := ℓ.isLt; omega

/-- The high-level unweighted budget-variance penalty `hlaBalanceReward` is non-positive. -/
theorem hlaBalanceReward_nonpos {N : ℕ} (R : Fin N → ℝ) : hlaBalanceReward R ≤ 0 := by
  rw [hlaBalanceReward_apply]; have := windowVariance_nonneg (List.ofFn R); linarith

/-- The high-level sensitivity-alignment bonus `hlaSensitivityReward` is non-negative. -/
theorem hlaSensitivityReward_nonneg {N : ℕ} (s R : Fin N → ℝ) :
    0 ≤ hlaSensitivityReward s R := by
  classical
  rw [hlaSensitivityReward_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [hlaSensitivityBlockTerm_apply]; split_ifs <;> linarith

/-- The high-level global target-adherence term `hlaGlobalReward` is non-positive. -/
theorem hlaGlobalReward_nonpos (rBar nuStar : ℝ) : hlaGlobalReward rBar nuStar ≤ 0 := by
  rw [hlaGlobalReward_apply]; have := abs_nonneg (rBar - nuStar); linarith

/-- `hlaGlobalReward` equals `0` if and only if the mean block target matches $\bar{\nu}^*$. -/
theorem hlaGlobalReward_eq_zero_iff (rBar nuStar : ℝ) :
    hlaGlobalReward rBar nuStar = 0 ↔ rBar = nuStar := by
  rw [hlaGlobalReward_apply]; simp [sub_eq_zero]

/-- Proposing a more aggressive mean target ($\bar{R} < \bar{\nu}^{(t-1)}$) after exceeding the
allowed accuracy drop ($\Delta\mathcal{A}^{(t-1)} > \Delta_{\mathrm{acc}}$) yields a strictly
negative cycle-feedback reward `hlaDynamicReward`. -/
theorem hlaDynamicReward_neg_of_drop_and_aggressive {prevDrop maxDrop prevNu nuStar rBar : ℝ}
    (hDrop : maxDrop < prevDrop) (hAgg : rBar < prevNu) :
    hlaDynamicReward prevDrop maxDrop prevNu nuStar rBar < 0 := by
  rw [hlaDynamicReward_apply]
  split_ifs with h1 <;> first | linarith | exact absurd ⟨hDrop, hAgg⟩ h1

/-- Cold-start calibration `logitMSE` is always non-negative. -/
theorem logitMSE_nonneg {numSamples numClasses : ℕ}
    (comp base : Fin numSamples → EuclideanSpace ℝ (Fin numClasses)) :
    0 ≤ logitMSE comp base := by
  rw [logitMSE_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- For a non-empty calibration set, `logitMSE` vanishes if and only if compressed and baseline
logit vectors agree on every calibration sample. -/
theorem logitMSE_eq_zero_iff {numSamples numClasses : ℕ} (hSamples : 0 < numSamples)
    (comp base : Fin numSamples → EuclideanSpace ℝ (Fin numClasses)) :
    logitMSE comp base = 0 ↔ comp = base := by
  have hpos : (0 : ℝ) < (numSamples : ℝ) := Nat.cast_pos.mpr hSamples
  rw [logitMSE_apply, div_eq_zero_iff]
  simp only [ne_of_gt hpos, or_false, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero, funext_iff]

/-- Replay-buffer regression loss `surrogateLoss` is always non-negative. -/
theorem surrogateLoss_nonneg {bufSize : ℕ} (pred actual : Fin bufSize → ℝ) :
    0 ≤ surrogateLoss pred actual := by
  rw [surrogateLoss_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- On a non-empty replay buffer, `surrogateLoss` vanishes if and only if surrogate predictions
match ground-truth post-fine-tuning accuracies at every buffer entry. -/
theorem surrogateLoss_eq_zero_iff {bufSize : ℕ} (hBuf : 0 < bufSize)
    (pred actual : Fin bufSize → ℝ) :
    surrogateLoss pred actual = 0 ↔ pred = actual := by
  have hpos : (0 : ℝ) < (bufSize : ℝ) := Nat.cast_pos.mpr hBuf
  rw [surrogateLoss_apply, div_eq_zero_iff]
  simp only [ne_of_gt hpos, or_false, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero, funext_iff]

/-- The fifth coordinate (joint pruning and sub-8-bit indicator) of `encodeKernelFeatures`
always lies in `[1 / 2, 1]`. -/
theorem encodeKernelFeatures_joint_mem_Icc (c : KernelAssignment) :
    1 / 2 ≤ encodeKernelFeatures c 4 ∧ encodeKernelFeatures c 4 ≤ 1 := by
  classical rw [encodeKernelFeatures_four]; split_ifs <;> norm_num

/-- Active-learning best-checkpoint accuracy tracker initialized at $\mathcal{A}^* = 0$ and
updated monotonically across cycle evaluations via `List.foldl max 0`. -/
def trackBestAccuracy (evals : List ℝ) : ℝ := evals.foldl max 0

theorem trackBestAccuracy_def : trackBestAccuracy = fun evals ↦ evals.foldl max 0 := by rfl

@[simp]
theorem trackBestAccuracy_apply (evals : List ℝ) :
    trackBestAccuracy evals = evals.foldl max 0 := by rfl

private theorem le_foldl_max_init (init : ℝ) (L : List ℝ) : init ≤ L.foldl max init := by
  induction L generalizing init with
  | nil => exact le_refl init
  | cons hd tl ih => exact le_trans (le_max_left init hd) (ih (max init hd))

private theorem le_foldl_max_of_mem (init : ℝ) {L : List ℝ} {a : ℝ} (ha : a ∈ L) :
    a ≤ L.foldl max init := by
  induction L generalizing init with
  | nil => cases ha
  | cons hd tl ih =>
    rcases List.mem_cons.mp ha with rfl | htl
    · exact le_trans (le_max_right init a) (le_foldl_max_init (max init a) tl)
    · exact ih (max init hd) htl

private theorem foldl_max_eq_init_or_mem (init : ℝ) (L : List ℝ) :
    L.foldl max init = init ∨ L.foldl max init ∈ L := by
  induction L generalizing init with
  | nil => exact Or.inl rfl
  | cons hd tl ih =>
    rcases ih (max init hd) with hEq | hMem
    · rcases max_choice init hd with hInit | hHd
      · exact Or.inl (hEq.trans hInit)
      · exact Or.inr (List.mem_cons.mpr (Or.inl (hEq.trans hHd)))
    · exact Or.inr (List.mem_cons_of_mem hd hMem)

/-- Every evaluated cycle accuracy is bounded above by `trackBestAccuracy`. -/
theorem le_trackBestAccuracy_of_mem {evals : List ℝ} {a : ℝ} (ha : a ∈ evals) :
    a ≤ trackBestAccuracy evals := le_foldl_max_of_mem 0 ha

/-- `trackBestAccuracy` is either the initial floor `0` or achieved by one of the evaluated
cycle checkpoints. -/
theorem trackBestAccuracy_mem_or_zero (evals : List ℝ) :
    trackBestAccuracy evals = 0 ∨ trackBestAccuracy evals ∈ evals :=
  foldl_max_eq_init_or_mem 0 evals

/-! ### 12-Block, 48-Kernel DeiT-Small Architecture and Joint Non-Vacuity Instance -/

/-- Per-kernel FP32 weight counts `(442368, 147456, 589824, 589824)` of the four linear
projections (QKV, attention output projection, MLP FC1, MLP FC2) in a DeiT-Small encoder block
of embedding width `384`. -/
@[expose]
def deitSmallKernelParams : ℕ → ℕ
  | 0 => 442368
  | 1 => 147456
  | 2 => 589824
  | _ => 589824

/-- Block-kernel decomposition of DeiT-Small into `12` encoder blocks of `4` linear projection
kernels each (`48` kernels total). -/
@[expose]
def deitSmallArchitecture : BlockArchitecture where
  numBlocks := 12
  numKernels := fun _ ↦ 4
  paramCount := fun _ k ↦ deitSmallKernelParams k.val

/-- `deitSmallArchitecture` has a non-zero number of encoder blocks. -/
instance instNeZeroDeitSmallNumBlocks : NeZero deitSmallArchitecture.numBlocks := ⟨by decide⟩

@[simp] theorem deitSmallArchitecture_numBlocks : deitSmallArchitecture.numBlocks = 12 := by rfl
@[simp] theorem deitSmallArchitecture_numKernels (i : Fin deitSmallArchitecture.numBlocks) :
    deitSmallArchitecture.numKernels i = 4 := by rfl
@[simp] theorem deitSmallArchitecture_paramCount (i : Fin deitSmallArchitecture.numBlocks)
    (k : Fin (deitSmallArchitecture.numKernels i)) :
    deitSmallArchitecture.paramCount i k = deitSmallKernelParams k.val := by rfl

/-- DeiT-Small comprises exactly `48` compressible kernels across its `12` encoder blocks. -/
theorem deitSmallArchitecture_totalKernels : deitSmallArchitecture.totalKernels = 48 := by simp

private theorem deitSmallArchitecture_blockParamCount (i : Fin deitSmallArchitecture.numBlocks) :
    deitSmallArchitecture.blockParamCount i = 1769472 := by
  rw [BlockArchitecture.blockParamCount_apply]
  change ∑ k : Fin 4, deitSmallKernelParams k.val = 1769472; rw [Fin.sum_univ_four]; rfl

private theorem deitSmallArchitecture_totalParamCount :
    deitSmallArchitecture.totalParamCount = 21233664 := by
  rw [BlockArchitecture.totalParamCount_apply]; simp only [deitSmallArchitecture_blockParamCount]
  rfl

/-- Concrete 12-block DeiT-Small instance exhibiting non-constant empirical Fisher gradients
spanning high ($s_i > 0.7$), moderate ($0.3 \le s_i \le 0.7$), and low ($s_i < 0.3$)
sensitivity blocks together with sensitivity-adjusted `BlockBudget` allocations and decoded
`LLAKernelAction` assignments satisfying $4 \le \mathrm{CR} \le 20$,
$P_{\mathrm{sens}}(s_0, \bar{\nu}_0) \in (0, 12)$, and $R_{\mathrm{sens}} > 0$. -/
theorem exists_deitSmall_joint_hirelc_instance :
    ∃ (grad : Fin deitSmallArchitecture.numBlocks → Fin 4 → Fin 2 → ℝ)
      (budgets : Fin deitSmallArchitecture.numBlocks → BlockBudget)
      (actions : ∀ i : Fin deitSmallArchitecture.numBlocks,
        Fin (deitSmallArchitecture.numKernels i) → LLAKernelAction defaultActionResolution),
      let s : Fin deitSmallArchitecture.numBlocks → ℝ :=
        fun i ↦ blockSensitivityScore (fun i' ↦ blockFisherSum (grad i')) i
      let c : NetworkAssignment deitSmallArchitecture :=
        fun i k ↦ decodeKernelActionWithBudget defaultActionResolution 8 0 (budgets i)
          (some .int) none (actions i k)
      let R : Fin deitSmallArchitecture.numBlocks → ℝ := fun i ↦ (budgets i).targetRetained
      let i₀ : Fin deitSmallArchitecture.numBlocks := 0
      let i₂ : Fin deitSmallArchitecture.numBlocks := ⟨2, by decide⟩
      let i₆ : Fin deitSmallArchitecture.numBlocks := ⟨6, by decide⟩
      (7 / 10 < s i₀ ∧ (3 / 10 ≤ s i₂ ∧ s i₂ ≤ 7 / 10) ∧ s i₆ < 3 / 10) ∧
      (∀ i k, 4 ≤ (c i k).bitwidth ∧ (c i k).bitwidth ≤ 8 ∧
        1 - 3 / 5 ≤ (c i k).keepRatio ∧ (c i k).keepRatio ≤ 1 ∧
        configuredNuMin 4 (3 / 5) ≤ kernelRetainedFraction (c i k) ∧
        kernelRetainedFraction (c i k) ≤ configuredNuMax 8 0) ∧
      (4 ≤ compressionRatio deitSmallArchitecture c ∧
        compressionRatio deitSmallArchitecture c ≤ 20) ∧
      (0 < sensitivityPenalty (s i₀) (blockRetainedFraction deitSmallArchitecture i₀ (c i₀)) ∧
        sensitivityPenalty (s i₀) (blockRetainedFraction deitSmallArchitecture i₀ (c i₀)) < 12) ∧
      0 < hlaSensitivityReward s R := by
  classical
  have h14 : 14 < defaultActionResolution + 1 := by simp
  have h0 : 0 < defaultActionResolution + 1 := by simp
  let grad : Fin deitSmallArchitecture.numBlocks → Fin 4 → Fin 2 → ℝ :=
    fun i _ _ ↦ 12 - (i.val : ℝ)
  let s : Fin deitSmallArchitecture.numBlocks → ℝ :=
    fun i ↦ blockSensitivityScore (fun i' ↦ blockFisherSum (grad i')) i
  let budgets : Fin deitSmallArchitecture.numBlocks → BlockBudget := fun i ↦
    if i.val < 2 then buildBlockBudget (s i) ⟨1, by decide⟩ (1 / 5) 8 .quantization 2
    else if i.val < 6 then buildBlockBudget (s i) ⟨2, by decide⟩ (1 / 5) 6 .auto 2
    else buildBlockBudget (s i) ⟨3, by decide⟩ (1 / 2) 4 .pruning 2
  let actions : ∀ i : Fin deitSmallArchitecture.numBlocks,
      Fin (deitSmallArchitecture.numKernels i) → LLAKernelAction defaultActionResolution :=
    fun i _ ↦
      if i.val < 2 then ⟨⟨14, h14⟩, ⟨14, h14⟩, 0, ⟨2, by decide⟩⟩
      else ⟨⟨0, h0⟩, ⟨14, h14⟩, 0, 0⟩
  refine ⟨grad, budgets, actions, ?_⟩
  have hFisher : ∀ i : Fin deitSmallArchitecture.numBlocks,
      blockFisherSum (grad i) = 4 * (12 - (i.val : ℝ)) ^ 2 := by
    intro i; simp only [blockFisherSum_apply, empiricalFisher_apply, grad]; norm_num
  have hMax : maxBlockFisher (fun i' ↦ blockFisherSum (grad i')) = 576 := by
    rw [maxBlockFisher_apply]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [hFisher i]
      have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      have hi12 : (i.val : ℝ) ≤ 12 := by exact_mod_cast le_of_lt i.isLt
      nlinarith
    · have hf0 : blockFisherSum (grad 0) = 576 := by rw [hFisher 0]; norm_num
      rw [← hf0]; exact Finset.le_sup' (fun i' ↦ blockFisherSum (grad i')) (Finset.mem_univ 0)
  have hs_eq : ∀ i : Fin deitSmallArchitecture.numBlocks,
      s i = (12 - (i.val : ℝ)) ^ 2 / 144 := by
    intro i; dsimp [s]; rw [blockSensitivityScore_apply, hFisher i, hMax]; ring
  let c : NetworkAssignment deitSmallArchitecture :=
    fun i k ↦ decodeKernelActionWithBudget defaultActionResolution 8 0 (budgets i)
      (some .int) none (actions i k)
  have hc_bw : ∀ i k, (c i k).bitwidth = if i.val < 2 then 8 else if i.val < 6 then 6 else 4 := by
    intro i k; change (decodeKernelActionWithBudget _ _ _ _ _ _ _).bitwidth = _
    dsimp [budgets, actions]; split_ifs <;> simp [decodeBitwidth_apply]
  have hc_kr : ∀ i k,
      (c i k).keepRatio = if i.val < 2 then 4 / 5 else if i.val < 6 then 4 / 5 else 1 / 2 := by
    intro i k; change (decodeKernelActionWithBudget _ _ _ _ _ _ _).keepRatio = _
    dsimp [budgets, actions]
    split_ifs <;> simp [decodeKeepRatio_apply, clipReal_apply] <;> norm_num
  have hKerRet : ∀ i k,
      kernelRetainedFraction (c i k) =
        if i.val < 2 then 1 / 5 else if i.val < 6 then 3 / 20 else 1 / 16 := by
    intro i k; rw [kernelRetainedFraction_apply, hc_bw i k, hc_kr i k]; split_ifs <;> norm_num
  have hBlockRet : ∀ i : Fin deitSmallArchitecture.numBlocks,
      blockRetainedFraction deitSmallArchitecture i (c i) =
        if i.val < 2 then 1 / 5 else if i.val < 6 then 3 / 20 else 1 / 16 := by
    intro i; rw [blockRetainedFraction_apply, deitSmallArchitecture_blockParamCount i]
    simp only [hKerRet i, deitSmallArchitecture_paramCount]
    change (∑ k : Fin 4, (deitSmallKernelParams k.val : ℝ) * _) / (1769472 : ℝ) = _
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, deitSmallKernelParams]
    split_ifs <;> norm_num
  have hGlobRet : globalRetainedFraction deitSmallArchitecture c = 11 / 96 := by
    rw [globalRetainedFraction_apply, deitSmallArchitecture_totalParamCount]
    simp only [deitSmallArchitecture_blockParamCount, hBlockRet]
    change (∑ i : Fin 12, (1769472 : ℝ) *
      (if i.val < 2 then (1 / 5 : ℝ) else if i.val < 6 then 3 / 20 else 1 / 16)) /
      (21233664 : ℝ) = 11 / 96
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change 7 / 10 < s 0 ∧ (3 / 10 ≤ s ⟨2, _⟩ ∧ s ⟨2, _⟩ ≤ 7 / 10) ∧ s ⟨6, _⟩ < 3 / 10
    simp only [hs_eq]; norm_num
  · intro i k
    change 4 ≤ (c i k).bitwidth ∧ (c i k).bitwidth ≤ 8 ∧ 1 - 3 / 5 ≤ (c i k).keepRatio ∧
      (c i k).keepRatio ≤ 1 ∧ configuredNuMin 4 (3 / 5) ≤ kernelRetainedFraction (c i k) ∧
      kernelRetainedFraction (c i k) ≤ configuredNuMax 8 0
    rw [configuredNuMin_apply, configuredNuMax_apply, hc_bw i k, hc_kr i k, hKerRet i k]
    split_ifs <;> norm_num
  · change 4 ≤ compressionRatio deitSmallArchitecture c ∧
      compressionRatio deitSmallArchitecture c ≤ 20
    rw [compressionRatio_apply, hGlobRet]; norm_num
  · change 0 < sensitivityPenalty (s 0) (blockRetainedFraction deitSmallArchitecture 0 (c 0)) ∧
      sensitivityPenalty (s 0) (blockRetainedFraction deitSmallArchitecture 0 (c 0)) < 12
    simp only [hs_eq, hBlockRet, sensitivityPenalty_apply, Fin.val_zero]; norm_num
  · rw [hlaSensitivityReward_apply]
    have hTermNonneg : ∀ i : Fin deitSmallArchitecture.numBlocks,
        0 ≤ hlaSensitivityBlockTerm (s i) (budgets i).targetRetained := by
      intro i; rw [hlaSensitivityBlockTerm_apply]; split_ifs <;> linarith
    have hTerm0 : 0 < hlaSensitivityBlockTerm (s 0) (budgets 0).targetRetained := by
      have hs0 : s 0 = 1 := by rw [hs_eq 0]; norm_num
      have hb0 : (budgets 0).targetRetained = 35 / 100 := by
        change (buildBlockBudget (s 0) ⟨1, by decide⟩ (1 / 5) 8 .quantization 2).targetRetained =
          35 / 100
        rw [buildBlockBudget_targetRetained, hs0, adjustHLATier_apply, hlaTierTarget_apply]
        norm_num
      rw [hlaSensitivityBlockTerm_apply, hs0, hb0]; norm_num
    exact lt_of_lt_of_le hTerm0
      (Finset.single_le_sum (fun i _ ↦ hTermNonneg i) (Finset.mem_univ 0))

end Papers.arxiv_2606_26002
