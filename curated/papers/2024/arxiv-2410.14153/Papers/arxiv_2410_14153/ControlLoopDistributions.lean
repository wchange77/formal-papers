module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Wanchun Liu, Dusit Niyato,
   Daniel Quevedo, Branka Vucetic, Yonghui Li, "Wireless Human-Machine Collaboration in Industry
   5.0", arXiv:2410.14153 (v1), https://arxiv.org/abs/2410.14153. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14153.Defs
public import Papers.arxiv_2410_14153.HarqChannelDistributions
public import PaperLib.Probability.MarkovChain.ReversibleBernstein
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Process.MarkovChain
public import Mathlib.Probability.Distributions.Geometric

/-!
# Stochastic Human Control Loop Cycle-Length Distributions

Stochastic cycle-length distributions between consecutive closed human control loops in Section
III-A.3 (`Human_Machine_Collaboration.tex`, `arXiv:2410.14153v1`, equations (14)--(19)):

1. **Consecutive human control loop count (`openHumanCountProb`, eq. 16)**: shifted geometric PMF
   $m \mapsto (1 - \bar{p}_H)\bar{p}_H^{m-1}$, normalization, moments, and `geometricMeasure`.
2. **SH delay sum convolution (`shDelayConv` vs `paperShDelayConv`, eq. 17)**: exact $m$-fold
   convolution, shift erratum (`paperShDelayConv_eq_shDelayConv_shift`), and independent-sum law.
3. **Markovian human lag sum (`lagSumProb`, eq. 18)**: finite-path sum probabilities over
   `TauCeti.Probability.markovChainLaw` and stationary marginal invariance.
4. **Conditional and marginal cycle length (`closedLoopIntervalCondProb`,
   `closedLoopIntervalProb`, eqs. 15 & 19)**: Tonelli normalization, support on $l \ge 3$,
   error-free specialization, and finite mean plus exponential moment summability.

## Main declarations

* `openHumanCountProb`, `hasSum_openHumanCountProb_eq_one`, `summable_mul_openHumanCountProb_pow`,
  `tsum_nat_mul_openHumanCountProb`, `openHumanCountProb_eq_geometricMeasure`.
* `shDelayConv`, `paperShDelayConv`, `hasSum_shDelayConv_eq_one`,
  `paperShDelayConv_eq_shDelayConv_shift`, `pmf_sum_eq_shDelayConv`.
* `lagSumProb`, `sum_lagSumProb_eq_one`, `lagSumProb_eq_markovChainLaw`,
  `markovChainLaw_eval_eq_of_isStationaryMeasure`.
* `closedLoopIntervalCondProb`, `paperClosedLoopIntervalCondProb`, `closedLoopIntervalProb`,
  `prob_sum_shDelay_add_markovLag_add_eq_closedLoopIntervalCondProb`,
  `hasSum_closedLoopIntervalProb_eq_one`, `summable_nat_mul_shDelayProb`,
  `summable_rpow_mul_closedLoopIntervalProb`, `summable_nat_mul_closedLoopIntervalProb`,
  `tsum_nat_mul_closedLoopIntervalProb`.

## Source correspondence

* `Human_Machine_Collaboration.tex` (`arXiv:2410.14153v1`), Section III-A.3, eqs. (14)--(19).

## Formalization Notes

* `\label{eq:DistriS-H}` (eq. 17) writes $w_{k-i+1}$ instead of $w_{k-i}$, shifting indices by
  $m - 1$ (`paperShDelayConv_eq_shDelayConv_shift`). `\label{eq:CondiProb}` (eq. 19) similarly
  writes $v_{l-m-k+1,m}$ instead of $v_{l-m-k,m}$. Both exact and verbatim forms are formalized.
-/

public section

namespace Papers.arxiv_2410_14153

open Function MeasureTheory ProbabilityTheory Filter Topology BigOperators Matrix
open scoped ENNReal NNReal unitInterval

/-! ### 1. Consecutive Human Control Loop Count Distribution (Equation 16) -/

section OpenHumanCount

/-- Equation (16): probability $\mathbb{P}[M = m] = (1 - \bar{p}_H)
\bar{p}_H^{m-1}$ for $m \ge 1$ (and $0$ at $m = 0$) of $m$ human control loops per cycle. -/
def openHumanCountProb (pBarH : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else (1 - pBarH) * pBarH ^ (m - 1)

lemma openHumanCountProb_def (pBarH : ℝ) (m : ℕ) :
    openHumanCountProb pBarH m = if m = 0 then 0 else (1 - pBarH) * pBarH ^ (m - 1) := by rfl

@[simp, grind =]
lemma openHumanCountProb_zero (pBarH : ℝ) : openHumanCountProb pBarH 0 = 0 := by rfl

@[simp, grind =]
lemma openHumanCountProb_succ (pBarH : ℝ) (n : ℕ) :
    openHumanCountProb pBarH (n + 1) = (1 - pBarH) * pBarH ^ n := by simp [openHumanCountProb]

/-- Nonnegativity of `openHumanCountProb pBarH m` when `pBarH ∈ Set.Icc 0 1`. -/
theorem openHumanCountProb_nonneg {pBarH : ℝ} (hp : pBarH ∈ Set.Icc 0 1) (m : ℕ) :
    0 ≤ openHumanCountProb pBarH m := by
  rcases m with _ | n
  · simp
  · exact openHumanCountProb_succ pBarH n ▸ mul_nonneg (sub_nonneg.mpr hp.2) (pow_nonneg hp.1 n)

/-- Normalization $\sum_{m=0}^\infty \mathbb{P}[M = m] = 1$ for $0 \le \bar{p}_H < 1$. -/
theorem hasSum_openHumanCountProb_eq_one {pBarH : ℝ} (hp0 : 0 ≤ pBarH) (hp1 : pBarH < 1) :
    HasSum (openHumanCountProb pBarH) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, openHumanCountProb_zero, sub_zero,
    openHumanCountProb_succ]
  simpa [mul_inv_cancel₀ (sub_ne_zero.mpr hp1.ne')] using
    (hasSum_geometric_of_lt_one hp0 hp1).mul_left (1 - pBarH)

/-- Exponential moments $\sum_m r^m \mathbb{P}[M = m]$ converge whenever $|r \bar{p}_H| < 1$. -/
theorem summable_mul_openHumanCountProb_pow {pBarH r : ℝ} (hr : |r * pBarH| < 1) :
    Summable (fun m : ℕ ↦ r ^ m * openHumanCountProb pBarH m) := by
  rw [← summable_nat_add_iff 1]
  refine ((summable_geometric_of_abs_lt_one hr).mul_left (r * (1 - pBarH))).congr fun n ↦ ?_
  rw [openHumanCountProb_succ, pow_succ', mul_pow]; ring

/-- Error-free HA downlink (`pBarH = 0`): `openHumanCountProb 0` is the unit mass at `1`. -/
theorem openHumanCountProb_errorFree :
    openHumanCountProb 0 1 = 1 ∧ ∀ m, m ≠ 1 → openHumanCountProb 0 m = 0 := by
  refine ⟨by simp, fun m hm ↦ ?_⟩
  rcases m with _ | _ | n
  · simp
  · exact absurd rfl hm
  · simp

private lemma hasSum_nat_mul_openHumanCountProb {pBarH : ℝ} (hp0 : 0 ≤ pBarH) (hp1 : pBarH < 1) :
    HasSum (fun m : ℕ ↦ (m : ℝ) * openHumanCountProb pBarH m) (1 / (1 - pBarH)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, openHumanCountProb_zero,
    mul_zero, sub_zero]
  have hnorm : ‖pBarH‖ < 1 := by rwa [Real.norm_of_nonneg hp0]
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h2 := hasSum_geometric_of_lt_one hp0 hp1
  have hne : 1 - pBarH ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have hval : (1 - pBarH) * (pBarH / (1 - pBarH) ^ 2 + (1 - pBarH)⁻¹) = 1 / (1 - pBarH) := by
    field_simp
    ring
  have hshift :
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * openHumanCountProb pBarH (n + 1)) =
        fun n : ℕ ↦ (1 - pBarH) * ((n : ℝ) * pBarH ^ n + pBarH ^ n) := by
    ext n
    rw [openHumanCountProb_succ, Nat.cast_succ]
    ring
  rw [hshift, ← hval]
  exact (h1.add h2).mul_left (1 - pBarH)

/-- Expected consecutive open human control loop count $\mathbb{E}[M] = 1 / (1 - \bar{p}_H)$
for $0 \le \bar{p}_H < 1$. -/
theorem tsum_nat_mul_openHumanCountProb {pBarH : ℝ} (hp0 : 0 ≤ pBarH) (hp1 : pBarH < 1) :
    (∑' m : ℕ, (m : ℝ) * openHumanCountProb pBarH m) = 1 / (1 - pBarH) :=
  (hasSum_nat_mul_openHumanCountProb hp0 hp1).tsum_eq

/-- Bridge to `ProbabilityTheory.geometricMeasure` for `pBarH ∈ [0, 1)`. -/
theorem openHumanCountProb_eq_geometricMeasure {pBarH : ℝ} (hp0 : 0 ≤ pBarH) (hp1 : pBarH < 1)
    (n : ℕ) :
    openHumanCountProb pBarH (n + 1) =
      (geometricMeasure ⟨1 - pBarH, ⟨sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩⟩).real {n} := by
  let p : unitInterval := ⟨1 - pBarH, ⟨sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩⟩
  have hp_ne : p ≠ 0 := fun h ↦ by
    have hval : (1 : ℝ) - pBarH = 0 := congrArg Subtype.val h; linarith
  rw [geometricMeasure_real_singleton hp_ne n, openHumanCountProb_succ]
  change (1 - pBarH) * pBarH ^ n = (1 - (1 - pBarH)) ^ n * (1 - pBarH); ring

end OpenHumanCount

/-! ### 2. SH Delay Sum Convolution (Equation 17) -/

section ShDelayConvolution

/-- Corrected $m$-fold discrete convolution $w_{k,m}$ of an SH delay PMF `w` (eq. 17). -/
def shDelayConv (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k ↦ if k = 0 then 1 else 0
  | 1 => w
  | m + 2 => fun k ↦ ∑ i ∈ Finset.Icc 1 k, shDelayConv w (m + 1) i * w (k - i)

lemma shDelayConv_def (w : ℕ → ℝ) :
    shDelayConv w = fun m ↦ match m with
      | 0 => fun k ↦ if k = 0 then 1 else 0
      | 1 => w
      | m + 2 => fun k ↦ ∑ i ∈ Finset.Icc 1 k, shDelayConv w (m + 1) i * w (k - i) := by
  ext m k; cases m with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp, grind =]
lemma shDelayConv_zero_apply (w : ℕ → ℝ) (k : ℕ) :
    shDelayConv w 0 k = if k = 0 then 1 else 0 := by rfl

@[simp, grind =]
lemma shDelayConv_one_apply (w : ℕ → ℝ) (k : ℕ) : shDelayConv w 1 k = w k := by rfl

lemma shDelayConv_succ_apply (w : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    shDelayConv w (m + 1) k = ∑ i ∈ Finset.Icc 1 k, shDelayConv w m i * w (k - i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm; rfl

/-- Verbatim formula in `\label{eq:DistriS-H}` (eq. 17) with shifted index `w (k - i + 1)`. -/
def paperShDelayConv (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k ↦ if k = 0 then 1 else 0
  | 1 => w
  | m + 2 => fun k ↦ ∑ i ∈ Finset.Icc 1 k, paperShDelayConv w (m + 1) i * w (k - i + 1)

lemma paperShDelayConv_def (w : ℕ → ℝ) :
    paperShDelayConv w = fun m ↦ match m with
      | 0 => fun k ↦ if k = 0 then 1 else 0
      | 1 => w
      | m + 2 => fun k ↦ ∑ i ∈ Finset.Icc 1 k, paperShDelayConv w (m + 1) i * w (k - i + 1) := by
  ext m k; cases m with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp, grind =]
lemma paperShDelayConv_one_apply (w : ℕ → ℝ) (k : ℕ) : paperShDelayConv w 1 k = w k := by rfl

/-- Nonnegativity of `shDelayConv w m k` when `w` is nonnegative. -/
theorem shDelayConv_nonneg {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (m k : ℕ) :
    0 ≤ shDelayConv w m k := by
  induction m generalizing k with
  | zero => simp; split_ifs <;> norm_num
  | succ m ih =>
    cases m with
    | zero => exact hw k
    | succ n =>
      rw [shDelayConv_succ_apply w (Nat.le_add_left 1 n)]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ih i) (hw _)

/-- Support lower bound: if `w 0 = 0`, then `shDelayConv w m k = 0` whenever `k < m`. -/
theorem shDelayConv_zero_of_lt {w : ℕ → ℝ} (hw0 : w 0 = 0) :
    ∀ {m k : ℕ}, k < m → shDelayConv w m k = 0
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | 1, k, hk => by
    obtain rfl : k = 0 := by omega
    rw [shDelayConv_one_apply, hw0]
  | n + 2, k, hk => by
    rw [shDelayConv_succ_apply w (Nat.le_add_left 1 n)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    by_cases hilt : i < n + 1
    · rw [shDelayConv_zero_of_lt hw0 hilt, zero_mul]
    · rw [show k - i = 0 by omega, hw0, mul_zero]

/-- Rewrite `(m + 1)`-fold SH delay convolution as a `Finset.range (k + 1)` Cauchy sum when
`w 0 = 0` and `1 ≤ m`. -/
lemma shDelayConv_succ_eq_sum_range {w : ℕ → ℝ} (hw0 : w 0 = 0) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    shDelayConv w (m + 1) k = ∑ i ∈ Finset.range (k + 1), shDelayConv w m i * w (k - i) := by
  rw [shDelayConv_succ_apply w hm, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    shDelayConv_zero_of_lt hw0 hm, zero_mul, zero_add]; rfl

/-- Shift relation between verbatim `paperShDelayConv` (eq. 17) and `shDelayConv`: for $m \ge 1$
and $w_0 = 0$, $w_{k,m}^{\mathrm{paper}} = w_{k + m - 1, m}$ for all $k \in \mathbb{N}$. -/
theorem paperShDelayConv_eq_shDelayConv_shift {w : ℕ → ℝ} (hw0 : w 0 = 0) {m : ℕ} (hm : 1 ≤ m)
    (k : ℕ) :
    paperShDelayConv w m k = shDelayConv w m (k + m - 1) := by
  induction m, hm using Nat.le_induction generalizing k with
  | base => simp
  | succ m hm ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [show paperShDelayConv w (n + 1 + 1) 0 = 0 by simp [paperShDelayConv],
        show 0 + (n + 1 + 1) - 1 = n + 1 by omega, shDelayConv_zero_of_lt hw0 (by omega)]
    · have hLHS : paperShDelayConv w (n + 1 + 1) k =
          ∑ i ∈ Finset.Icc 1 k, paperShDelayConv w (n + 1) i * w (k - i + 1) := rfl
      rw [hLHS, show k + (n + 1 + 1) - 1 = k + n + 1 by omega,
        shDelayConv_succ_apply w (Nat.le_add_left 1 n)]
      symm
      rw [← Finset.sum_subset (s₁ := Finset.Icc (n + 1) (k + n))
        (by intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega)]
      · refine Finset.sum_bij (fun j _ ↦ j - n) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro i hi; simp only [Finset.mem_Icc] at hi
          exact ⟨i + n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Icc] at hj
          rw [ih (j - n), show j - n + (n + 1) - 1 = j by omega,
            show k - (j - n) + 1 = k + n + 1 - j by omega]
      · intro j hj hnot; simp only [Finset.mem_Icc] at hj hnot
        by_cases hjn : j ≤ n
        · rw [shDelayConv_zero_of_lt hw0 (by omega : j < n + 1), zero_mul]
        · rw [show j = k + n + 1 by omega, Nat.sub_self, hw0, mul_zero]

private lemma hasSum_pow_cauchy_nat {f g : ℕ → ℝ} {c Sf Sg : ℝ} (hc0 : 0 ≤ c)
    (hf0 : ∀ k, 0 ≤ f k) (hg0 : ∀ k, 0 ≤ g k)
    (hf : HasSum (fun k ↦ c ^ k * f k) Sf) (hg : HasSum (fun k ↦ c ^ k * g k) Sg) :
    HasSum (fun k ↦ c ^ k * ∑ i ∈ Finset.range (k + 1), f i * g (k - i)) (Sf * Sg) := by
  let fc : ℕ → ℝ := fun k ↦ c ^ k * f k
  let gc : ℕ → ℝ := fun k ↦ c ^ k * g k
  have hprod : Summable (fun x : ℕ × ℕ ↦ fc x.1 * gc x.2) := by
    rw [summable_prod_of_nonneg fun x ↦
      mul_nonneg (mul_nonneg (pow_nonneg hc0 _) (hf0 _)) (mul_nonneg (pow_nonneg hc0 _) (hg0 _))]
    refine ⟨fun x ↦ hg.summable.mul_left (fc x), ?_⟩
    exact (hf.summable.mul_right (∑' y, gc y)).congr fun x ↦ tsum_mul_left.symm
  have hsum := summable_sum_mul_range_of_summable_mul hprod
  have htsum := hf.summable.tsum_mul_tsum_eq_tsum_sum_range hg.summable hprod
  rw [hf.tsum_eq, hg.tsum_eq] at htsum
  have hcongr : (fun k ↦ ∑ i ∈ Finset.range (k + 1), fc i * gc (k - i)) =
      fun k ↦ c ^ k * ∑ i ∈ Finset.range (k + 1), f i * g (k - i) := by
    ext k; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_range] at hi; dsimp [fc, gc]
    rw [show c ^ k = c ^ i * c ^ (k - i) by rw [← pow_add, show i + (k - i) = k by omega]]; ring
  rw [hcongr] at hsum htsum
  exact htsum ▸ hsum.hasSum

private lemma hasSum_cauchy_nat {f g : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hg0 : ∀ k, 0 ≤ g k)
    (hf : HasSum f 1) (hg : HasSum g 1) :
    HasSum (fun k ↦ ∑ i ∈ Finset.range (k + 1), f i * g (k - i)) 1 := by
  have h := hasSum_pow_cauchy_nat zero_le_one hf0 hg0 (by simpa using hf) (by simpa using hg)
  simpa only [one_pow, one_mul] using h

/-- Normalization of `shDelayConv w m`: for `1 ≤ m`, `w 0 = 0`, `w ≥ 0`, and `HasSum w 1`,
`HasSum (shDelayConv w m) 1`. -/
theorem hasSum_shDelayConv_eq_one {w : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) (hw0 : w 0 = 0)
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : HasSum w 1) :
    HasSum (shDelayConv w m) 1 := by
  induction m, hm using Nat.le_induction with
  | base => exact (funext (shDelayConv_one_apply w)) ▸ hw_sum
  | succ m hm ih =>
    have hc := hasSum_cauchy_nat (shDelayConv_nonneg hw_nonneg m) hw_nonneg ih hw_sum
    exact (funext (shDelayConv_succ_eq_sum_range hw0 hm)) ▸ hc

/-- Law of the sum of `m` independent `ℕ`-valued random variables with common PMF `w` (`w 0 = 0`)
equals `shDelayConv w m k` at every `{k}`. -/
theorem pmf_sum_eq_shDelayConv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : Fin m → Ω → ℕ} {w : ℕ → ℝ} (hw0 : w 0 = 0)
    (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hlaw : ∀ i k, P.real {ω | X i ω = k} = w k) (k : ℕ) :
    P.real {ω | (∑ i : Fin m, X i ω) = k} = shDelayConv w m k := by
  induction m generalizing k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, shDelayConv_zero_apply]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [show {ω : Ω | 0 = k} = ∅ by ext ω; simp [hk.ne], Measure.real, measure_empty,
        ENNReal.toReal_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne']
  | succ m ih =>
    cases m with
    | zero =>
      rw [show {ω : Ω | (∑ i : Fin 1, X i ω) = k} = {ω | X 0 ω = k} by ext ω; simp,
        shDelayConv_one_apply]
      exact hlaw 0 k
    | succ n =>
      let S : Ω → ℕ := fun ω ↦ ∑ i : Fin (n + 1), X (Fin.castSucc i) ω
      let Y : Ω → ℕ := X (Fin.last (n + 1))
      have hsum_eq : {ω | (∑ i : Fin (n + 2), X i ω) = k} = {ω | S ω + Y ω = k} := by
        ext ω; simp [S, Y, Fin.sum_univ_castSucc]
      have ihS : ∀ i, P.real {ω | S ω = i} = shDelayConv w (n + 1) i :=
        ih (hindep.precomp (Fin.castSucc_injective (n + 1)))
          (fun i ↦ hmeas (Fin.castSucc i)) (fun i j ↦ hlaw (Fin.castSucc i) j)
      have hSY_indep : IndepFun S Y P := by
        have h := hindep.indepFun_finsetSum_of_notMem₀ hmeas
          (s := Finset.univ.map Fin.castSuccEmb) (i := Fin.last (n + 1)) (by simp)
        rwa [show (∑ x ∈ Finset.univ.map Fin.castSuccEmb, X x) = S by ext ω; simp [S]] at h
      have hS_meas : AEMeasurable S P :=
        Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hmeas (Fin.castSucc i)
      have hY_meas : AEMeasurable Y P := hmeas (Fin.last (n + 1))
      have hpart : {ω | S ω + Y ω = k} =
          ⋃ i ∈ Finset.range (k + 1), (S ⁻¹' {i} ∩ Y ⁻¹' {k - i}) := by
        ext ω; constructor
        · intro h
          have hk0 : S ω + Y ω = k := h
          exact Set.mem_biUnion (Finset.mem_range.mpr (by omega))
            ⟨rfl, Set.mem_singleton_iff.mpr (by omega)⟩
        · intro h
          rcases Set.mem_iUnion₂.mp h with ⟨i, hi, h1, h2⟩
          change S ω = i at h1; change Y ω = k - i at h2
          simp only [Finset.mem_range] at hi; change S ω + Y ω = k; omega
      have hdisj : Set.Pairwise (↑(Finset.range (k + 1)))
          (AEDisjoint P on fun i ↦ S ⁻¹' {i} ∩ Y ⁻¹' {k - i}) := fun i _ j _ hij ↦
        Disjoint.aedisjoint <| Set.disjoint_left.mpr fun ω h1 h2 ↦ hij (h1.1.symm.trans h2.1)
      have hnull_meas : ∀ i ∈ Finset.range (k + 1),
          NullMeasurableSet (S ⁻¹' {i} ∩ Y ⁻¹' {k - i}) P := fun i _ ↦
        (hS_meas.nullMeasurable (measurableSet_singleton i)).inter
          (hY_meas.nullMeasurable (measurableSet_singleton (k - i)))
      rw [hsum_eq, hpart, measureReal_biUnion_finset₀ hdisj hnull_meas,
        shDelayConv_succ_eq_sum_range hw0 (Nat.le_add_left 1 n) k]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinter := hSY_indep.measure_inter_preimage_eq_mul {i} {k - i}
        (measurableSet_singleton i) (measurableSet_singleton (k - i))
      rw [Measure.real, hinter, ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
      exact congrArg₂ (· * ·) (ihS i) (hlaw (Fin.last (n + 1)) (k - i))

end ShDelayConvolution

/-! ### 3. Markovian Human Control Lag Sum Distribution (Equation 18) -/

section MarkovLagSum

/-- Equation (18): probability $v_{k,m}$ that `m` consecutive steps of a
finite-state Markovian human lag chain `(M, v)` with state lag `lag : S → ℕ` sum to `k`. -/
def lagSumProb {S : Type*} [Fintype S] (M : Matrix S S ℝ) (v : S → ℝ) (lag : S → ℕ) :
    ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
    ∑ δ : Fin (n + 1) → S,
      if (∑ i : Fin (n + 1), lag (δ i)) = k then
        v (δ 0) * ∏ i : Fin n, M (δ i.castSucc) (δ i.succ)
      else 0

lemma lagSumProb_def {S : Type*} [Fintype S] (M : Matrix S S ℝ) (v : S → ℝ) (lag : S → ℕ)
    (m k : ℕ) :
    lagSumProb M v lag m k = match m with
      | 0 => if k = 0 then 1 else 0
      | n + 1 =>
        ∑ δ : Fin (n + 1) → S,
          if (∑ i : Fin (n + 1), lag (δ i)) = k then
            v (δ 0) * ∏ i : Fin n, M (δ i.castSucc) (δ i.succ)
          else 0 := by cases m <;> rfl

@[simp, grind =]
lemma lagSumProb_zero {S : Type*} [Fintype S] (M : Matrix S S ℝ) (v : S → ℝ) (lag : S → ℕ)
    (k : ℕ) :
    lagSumProb M v lag 0 k = if k = 0 then 1 else 0 := by rfl

/-- Single-step specialization (`m = 1`): sums `v s` over states `s` with `lag s = k`. -/
theorem lagSumProb_one {S : Type*} [Fintype S] (M : Matrix S S ℝ) (v : S → ℝ) (lag : S → ℕ)
    (k : ℕ) :
    lagSumProb M v lag 1 k = ∑ s : S, if lag s = k then v s else 0 := by
  simp only [lagSumProb, Fin.prod_univ_zero, mul_one]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ _ fun δ ↦ by simp

/-- Nonnegativity of `lagSumProb` when `M` and `v` are nonnegative. -/
theorem lagSumProb_nonneg {S : Type*} [Fintype S] {M : Matrix S S ℝ} {v : S → ℝ}
    (hM : ∀ s s', 0 ≤ M s s') (hv : ∀ s, 0 ≤ v s) (lag : S → ℕ) (m k : ℕ) :
    0 ≤ lagSumProb M v lag m k := by
  cases m with
  | zero => simp; split_ifs <;> norm_num
  | succ n =>
    refine Finset.sum_nonneg fun δ _ ↦ ?_
    split_ifs
    · exact mul_nonneg (hv _) (Finset.prod_nonneg fun i _ ↦ hM _ _)
    · exact le_rfl

/-- Support lower bound: if `∀ s, 1 ≤ lag s`, then `lagSumProb M v lag m k = 0` for `k < m`. -/
theorem lagSumProb_zero_of_lt {S : Type*} [Fintype S] (M : Matrix S S ℝ) (v : S → ℝ)
    {lag : S → ℕ} (hlag : ∀ s, 1 ≤ lag s) {m k : ℕ} (hk : k < m) :
    lagSumProb M v lag m k = 0 := by
  cases m with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ n =>
    refine Finset.sum_eq_zero fun δ _ ↦ ite_eq_right_iff.mpr fun hsum ↦ ?_
    have hge : n + 1 ≤ ∑ i : Fin (n + 1), lag (δ i) := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hlag (δ i)
    omega

private lemma sum_pathWeight_eq_one {S : Type*} [Fintype S] {M : Matrix S S ℝ} {v : S → ℝ}
    (hM : IsStochasticMatrix M) (hv : IsProbDist v) (n : ℕ) :
    (∑ δ : Fin (n + 1) → S, v (δ 0) * ∏ i : Fin n, M (δ i.castSucc) (δ i.succ)) = 1 := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, mul_one]
    exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ _ fun _ ↦ rfl).trans hv.sum_eq_one
  | succ n ih =>
    let e : (S × (Fin (n + 1) → S)) ≃ (Fin (n + 2) → S) := Fin.snocEquiv fun _ ↦ S
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    have hstep : ∀ p : Fin (n + 1) → S,
        (∑ s : S, v (e (s, p) 0) * ∏ i : Fin (n + 1), M (e (s, p) i.castSucc) (e (s, p) i.succ)) =
        v (p 0) * ∏ i : Fin n, M (p i.castSucc) (p i.succ) := by
      intro p
      have h0 : ∀ s : S, e (s, p) 0 = p 0 := fun s ↦
        Fin.snoc_castSucc (α := fun _ : Fin (n + 2) ↦ S) s p (0 : Fin (n + 1))
      have hprod : ∀ s : S,
          (∏ i : Fin (n + 1), M (e (s, p) i.castSucc) (e (s, p) i.succ)) =
          (∏ i : Fin n, M (p i.castSucc) (p i.succ)) * M (p (Fin.last n)) s := by
        intro s; rw [Fin.prod_univ_castSucc]; congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          change M (Fin.snoc (α := fun _ ↦ S) p s i.castSucc.castSucc)
            (Fin.snoc (α := fun _ ↦ S) p s i.castSucc.succ) = M (p i.castSucc) (p i.succ)
          rw [Fin.snoc_castSucc (α := fun _ ↦ S) s p, ← Fin.castSucc_succ,
            Fin.snoc_castSucc (α := fun _ ↦ S) s p]
        · change M (Fin.snoc (α := fun _ ↦ S) p s (Fin.last n).castSucc)
            (Fin.snoc (α := fun _ ↦ S) p s (Fin.last n).succ) = M (p (Fin.last n)) s
          rw [Fin.snoc_castSucc (α := fun _ ↦ S) s p, Fin.succ_last,
            Fin.snoc_last (α := fun _ ↦ S) s p]
      simp_rw [h0, hprod, ← mul_assoc, ← Finset.mul_sum, hM.2 (p (Fin.last n)), mul_one]
    simp_rw [hstep]; exact ih

/-- Normalization of `lagSumProb`: for a row-stochastic matrix `M` and probability vector `v`,
`HasSum (lagSumProb M v lag m) 1`. -/
theorem sum_lagSumProb_eq_one {S : Type*} [Fintype S] {M : Matrix S S ℝ} {v : S → ℝ}
    (hM : IsStochasticMatrix M) (hv : IsProbDist v) (lag : S → ℕ) (m : ℕ) :
    HasSum (lagSumProb M v lag m) 1 := by
  cases m with
  | zero => exact (funext (lagSumProb_zero M v lag)) ▸ hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  | succ n =>
    have hne : Nonempty S := hv.nonempty
    obtain ⟨smax, _, hsmax⟩ := Finset.exists_max_image Finset.univ lag Finset.univ_nonempty
    let K := (n + 1) * lag smax
    have hle_K : ∀ δ : Fin (n + 1) → S, ∑ i : Fin (n + 1), lag (δ i) ≤ K := fun δ ↦ by
      simpa [K] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        hsmax (δ i) (Finset.mem_univ _)
    have hvan : ∀ k ∉ Finset.range (K + 1), lagSumProb M v lag (n + 1) k = 0 := by
      intro k hk; simp only [Finset.mem_range, not_lt] at hk
      refine Finset.sum_eq_zero fun δ _ ↦ ite_eq_right_iff.mpr fun hsum ↦ ?_
      have := hle_K δ; omega
    have htot : (∑ k ∈ Finset.range (K + 1), lagSumProb M v lag (n + 1) k) = 1 := by
      simp only [lagSumProb]; rw [Finset.sum_comm]
      have hinner : ∀ δ : Fin (n + 1) → S,
          (∑ k ∈ Finset.range (K + 1),
            if (∑ i : Fin (n + 1), lag (δ i)) = k then
              v (δ 0) * ∏ i : Fin n, M (δ i.castSucc) (δ i.succ)
            else 0) = v (δ 0) * ∏ i : Fin n, M (δ i.castSucc) (δ i.succ) := fun δ ↦ by
        rw [Finset.sum_ite_eq]
        exact ite_eq_left_iff.mpr fun hnot ↦
          absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_K δ))) hnot
      simp_rw [hinner]; exact sum_pathWeight_eq_one hM hv n
    exact htot ▸ hasSum_sum_of_ne_finset_zero hvan

/-- Bridge to `TauCeti.Probability.markovChainLaw`: for `m ≥ 1`, `lagSumProb M v lag m k` equals
the path-law probability that the first `m` states' lags sum to `k`. -/
theorem lagSumProb_eq_markovChainLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {M : Matrix S S ℝ} (hM_nonneg : ∀ s s', 0 ≤ M s s') (hM_row : ∀ s, ∑ s' : S, M s s' = 1)
    {v : S → ℝ} (hv_nonneg : ∀ s, 0 ≤ v s) (hv_sum : ∑ s : S, v s = 1)
    (lag : S → ℕ) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (TauCeti.Probability.markovChainLaw (probVecMeasure v hv_nonneg hv_sum)
      (stochasticMatrixKernel M hM_nonneg hM_row)).real
      {ω : ℕ → S | (∑ i : Fin m, lag (ω i)) = k} = lagSumProb M v lag m k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let E : Set (Fin (n + 1) → S) := {δ | (∑ i : Fin (n + 1), lag (δ i)) = k}
  change (TauCeti.Probability.markovChainLaw (probVecMeasure v hv_nonneg hv_sum)
    (stochasticMatrixKernel M hM_nonneg hM_row)).real
    {ω : ℕ → S | (fun i : Fin (n + 1) ↦ ω i) ∈ E} = lagSumProb M v lag (n + 1) k
  rw [measureReal_markovChainLaw_prefix hv_nonneg hv_sum hM_nonneg hM_row n E]
  simp only [lagSumProb]
  exact Finset.sum_congr rfl fun δ _ ↦ by by_cases hδ : (∑ i, lag (δ i)) = k <;> simp [E, hδ]

/-- Stationary marginal invariance of `TauCeti.Probability.markovChainLaw` under
`IsStationaryMeasure M v`. -/
theorem markovChainLaw_eval_eq_of_isStationaryMeasure {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {M : Matrix S S ℝ} (hM_nonneg : ∀ s s', 0 ≤ M s s') (hM_row : ∀ s, ∑ s' : S, M s s' = 1)
    {v : S → ℝ} (hv_nonneg : ∀ s, 0 ≤ v s) (hv_sum : ∑ s : S, v s = 1)
    (hstat : IsStationaryMeasure M v) (n : ℕ) :
    (TauCeti.Probability.markovChainLaw (probVecMeasure v hv_nonneg hv_sum)
      (stochasticMatrixKernel M hM_nonneg hM_row)).map (fun ω ↦ ω n) =
      probVecMeasure v hv_nonneg hv_sum := by
  let ν := probVecMeasure v hv_nonneg hv_sum
  let κ := stochasticMatrixKernel M hM_nonneg hM_row
  have hinv : κ.Invariant ν := by
    rw [Kernel.invariant_iff_vecMul]; funext s; apply NNReal.eq
    have hs := congrFun hstat s
    simp only [vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul, Kernel.toMatrix_apply,
      probVecMeasure_apply_singleton, stochasticMatrixKernel_apply_singleton,
      ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal (hv_nonneg _),
      ENNReal.toReal_ofReal (hM_nonneg _ _), ν, κ] at hs ⊢
    exact hs
  induction n with
  | zero => exact TauCeti.Probability.markovChainLaw_map_eval_zero ν κ
  | succ n ih => rw [TauCeti.Probability.markovChainLaw_map_eval_succ, ih]; exact hinv.def

end MarkovLagSum

/-! ### 4. Conditional and Marginal Cycle-Length Distributions (Equations 15 & 19) -/

section CycleLengthDistributions

/-- Equation (19), corrected convolution index: conditional probability
$z_{l,m} = \mathbb{P}[L = l \mid M = m] = \sum_{k=1}^{l-m} w_{k,m} v_{l-m-k,m}$ for $l > m$. -/
def closedLoopIntervalCondProb (w v : ℕ → ℕ → ℝ) (m l : ℕ) : ℝ :=
  if l ≤ m then 0 else ∑ k ∈ Finset.Icc 1 (l - m), w m k * v m (l - m - k)

lemma closedLoopIntervalCondProb_def (w v : ℕ → ℕ → ℝ) (m l : ℕ) :
    closedLoopIntervalCondProb w v m l =
      if l ≤ m then 0 else ∑ k ∈ Finset.Icc 1 (l - m), w m k * v m (l - m - k) := by rfl

/-- Verbatim formula in `\label{eq:CondiProb}` (eq. 19) with `v m (l - m - k + 1)`. -/
def paperClosedLoopIntervalCondProb (w v : ℕ → ℕ → ℝ) (m l : ℕ) : ℝ :=
  if l ≤ m then 0 else ∑ k ∈ Finset.Icc 1 (l - m), w m k * v m (l - m - k + 1)

lemma paperClosedLoopIntervalCondProb_def (w v : ℕ → ℕ → ℝ) (m l : ℕ) :
    paperClosedLoopIntervalCondProb w v m l =
      if l ≤ m then 0 else ∑ k ∈ Finset.Icc 1 (l - m), w m k * v m (l - m - k + 1) := by rfl

/-- Equation (15): marginal cycle-length probability
$z_l = \mathbb{P}[L = l] = \sum_{m=0}^\infty z_{l,m}\mathbb{P}[M = m]$. -/
noncomputable def closedLoopIntervalProb (w v : ℕ → ℕ → ℝ) (pBarH : ℝ) (l : ℕ) : ℝ :=
  ∑' m : ℕ, closedLoopIntervalCondProb w v m l * openHumanCountProb pBarH m

lemma closedLoopIntervalProb_def (w v : ℕ → ℕ → ℝ) (pBarH : ℝ) (l : ℕ) :
    closedLoopIntervalProb w v pBarH l =
      ∑' m : ℕ, closedLoopIntervalCondProb w v m l * openHumanCountProb pBarH m := by rfl

/-- Nonnegativity of `closedLoopIntervalCondProb w v m l`. -/
theorem closedLoopIntervalCondProb_nonneg {w v : ℕ → ℕ → ℝ} {m : ℕ}
    (hw : ∀ k, 0 ≤ w m k) (hv : ∀ k, 0 ≤ v m k) (l : ℕ) :
    0 ≤ closedLoopIntervalCondProb w v m l := by
  rw [closedLoopIntervalCondProb_def]; split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (hv _)

/-- Law of the conditional cycle length $\sum_{i=1}^m X_i + Y + m$ for `m ≥ 1` independent SH
delays `X i` with common PMF `w` (`w 0 = 0`) and an independent total human lag `Y` with PMF `v m`
(`v m 0 = 0`) equals `closedLoopIntervalCondProb (shDelayConv w) v m l`. -/
theorem prob_sum_shDelay_add_markovLag_add_eq_closedLoopIntervalCondProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (hm : 1 ≤ m) {X : Fin m → Ω → ℕ} {Y : Ω → ℕ} {w : ℕ → ℝ} {v : ℕ → ℕ → ℝ}
    (hw0 : w 0 = 0) (hv0 : v m 0 = 0)
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hlawX : ∀ i k, P.real {ω | X i ω = k} = w k)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) Y P) (hY_meas : AEMeasurable Y P)
    (hlawY : ∀ k, P.real {ω | Y ω = k} = v m k) (l : ℕ) :
    P.real {ω | (∑ i : Fin m, X i ω) + Y ω + m = l} =
      closedLoopIntervalCondProb (shDelayConv w) v m l := by
  rcases le_or_gt l m with hle | hlt
  · rw [closedLoopIntervalCondProb_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    have hsub : {ω | (∑ i : Fin m, X i ω) + Y ω + m = l} ⊆ {ω | Y ω = 0} := by
      intro ω hω
      change (∑ i : Fin m, X i ω) + Y ω + m = l at hω
      change Y ω = 0
      omega
    have hle_real :
        P.real {ω | (∑ i : Fin m, X i ω) + Y ω + m = l} ≤ P.real {ω | Y ω = 0} :=
      measureReal_mono hsub
    have hnonneg : 0 ≤ P.real {ω | (∑ i : Fin m, X i ω) + Y ω + m = l} :=
      measureReal_nonneg
    linarith [hlawY 0]
  · rw [closedLoopIntervalCondProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]
    let S : Ω → ℕ := fun ω ↦ ∑ i : Fin m, X i ω
    have hS_meas : AEMeasurable S P :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX_meas i
    have hSY_indep : IndepFun S Y P :=
      hXY_indep.comp
        (Finset.measurable_fun_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
        measurable_id
    have hlawS : ∀ k, P.real {ω | S ω = k} = shDelayConv w m k :=
      pmf_sum_eq_shDelayConv hw0 hX_indep hX_meas hlawX
    let d := l - m
    have hsum_eq : {ω | (∑ i : Fin m, X i ω) + Y ω + m = l} = {ω | S ω + Y ω = d} := by
      ext ω
      change (∑ i : Fin m, X i ω) + Y ω + m = l ↔ (∑ i : Fin m, X i ω) + Y ω = l - m
      omega
    have hpart : {ω | S ω + Y ω = d} =
        ⋃ k ∈ Finset.range (d + 1), (S ⁻¹' {k} ∩ Y ⁻¹' {d - k}) := by
      ext ω; constructor
      · intro h
        have hd0 : S ω + Y ω = d := h
        exact Set.mem_biUnion (Finset.mem_range.mpr (by omega))
          ⟨rfl, Set.mem_singleton_iff.mpr (by omega)⟩
      · intro h
        rcases Set.mem_iUnion₂.mp h with ⟨k, hk, h1, h2⟩
        change S ω = k at h1; change Y ω = d - k at h2
        simp only [Finset.mem_range] at hk; change S ω + Y ω = d; omega
    have hdisj : Set.Pairwise (↑(Finset.range (d + 1)))
        (AEDisjoint P on fun k ↦ S ⁻¹' {k} ∩ Y ⁻¹' {d - k}) := fun i _ j _ hij ↦
      Disjoint.aedisjoint <| Set.disjoint_left.mpr fun ω h1 h2 ↦ hij (h1.1.symm.trans h2.1)
    have hnull_meas : ∀ k ∈ Finset.range (d + 1),
        NullMeasurableSet (S ⁻¹' {k} ∩ Y ⁻¹' {d - k}) P := fun k _ ↦
      (hS_meas.nullMeasurable (measurableSet_singleton k)).inter
        (hY_meas.nullMeasurable (measurableSet_singleton (d - k)))
    rw [hsum_eq, hpart, measureReal_biUnion_finset₀ hdisj hnull_meas, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ d)]
    have hinter0 := hSY_indep.measure_inter_preimage_eq_mul {0} {d - 0}
      (measurableSet_singleton 0) (measurableSet_singleton (d - 0))
    rw [Measure.real, hinter0, ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
    change P.real {ω | S ω = 0} * P.real {ω | Y ω = d - 0} +
      ∑ k ∈ Finset.Ico (0 + 1) d.succ, P.real (S ⁻¹' {k} ∩ Y ⁻¹' {d - k}) =
      ∑ k ∈ Finset.Icc 1 (l - m), shDelayConv w m k * v m (l - m - k)
    rw [hlawS 0, shDelayConv_zero_of_lt hw0 hm, zero_mul, zero_add]
    have hIco : Finset.Ico (0 + 1) d.succ = Finset.Icc 1 (l - m) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc, d]; omega
    rw [hIco]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinter := hSY_indep.measure_inter_preimage_eq_mul {k} {d - k}
      (measurableSet_singleton k) (measurableSet_singleton (d - k))
    rw [Measure.real, hinter, ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
    exact congrArg₂ (· * ·) (hlawS k) (hlawY (d - k))

private lemma hasSum_pow_closedLoopIntervalCondProb {w v : ℕ → ℕ → ℝ} {m : ℕ} {c Sw Sv : ℝ}
    (hc0 : 0 ≤ c) (hw0 : w m 0 = 0) (hv0 : v m 0 = 0)
    (hw_nonneg : ∀ k, 0 ≤ w m k) (hv_nonneg : ∀ k, 0 ≤ v m k)
    (hw_sum : HasSum (fun k ↦ c ^ k * w m k) Sw) (hv_sum : HasSum (fun k ↦ c ^ k * v m k) Sv) :
    HasSum (fun l ↦ c ^ l * closedLoopIntervalCondProb w v m l) (c ^ m * (Sw * Sv)) := by
  have hcauchy := hasSum_pow_cauchy_nat hc0 hw_nonneg hv_nonneg hw_sum hv_sum
  rw [← hasSum_nat_add_iff' 1] at hcauchy
  have hc0_term : (∑ j ∈ Finset.range 1,
      c ^ j * ∑ i ∈ Finset.range (j + 1), w m i * v m (j - i)) = 0 := by simp [hv0]
  rw [hc0_term, sub_zero] at hcauchy
  rw [← hasSum_nat_add_iff' (m + 1)]
  have hpref : (∑ l ∈ Finset.range (m + 1), c ^ l * closedLoopIntervalCondProb w v m l) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    simp only [Finset.mem_range] at hl
    rw [closedLoopIntervalCondProb_def, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, mul_zero]
  rw [hpref, sub_zero]
  have hfun : (fun n ↦ c ^ (n + (m + 1)) * closedLoopIntervalCondProb w v m (n + (m + 1))) =
      fun n ↦ c ^ m * (c ^ (n + 1) *
        ∑ i ∈ Finset.range (n + 1 + 1), w m i * v m (n + 1 - i)) := by
    ext n
    rw [closedLoopIntervalCondProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      show n + (m + 1) - m = n + 1 by omega, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega), hw0, zero_mul, zero_add, ← mul_assoc, ← pow_add,
      show m + (n + 1) = n + (m + 1) by omega]
    rfl
  exact hfun ▸ hcauchy.mul_left (c ^ m)

/-- Normalization of `closedLoopIntervalCondProb w v m` for PMFs on positive integers. -/
theorem hasSum_closedLoopIntervalCondProb_eq_one {w v : ℕ → ℕ → ℝ} {m : ℕ}
    (hw0 : w m 0 = 0) (hv0 : v m 0 = 0) (hw_nonneg : ∀ k, 0 ≤ w m k)
    (hv_nonneg : ∀ k, 0 ≤ v m k) (hw_sum : HasSum (w m) 1) (hv_sum : HasSum (v m) 1) :
    HasSum (closedLoopIntervalCondProb w v m) 1 := by
  have h := hasSum_pow_closedLoopIntervalCondProb zero_le_one hw0 hv0 hw_nonneg hv_nonneg
    (by simpa using hw_sum) (by simpa using hv_sum)
  simpa only [one_pow, one_mul] using h

/-- Summability of the `m`-series defining `closedLoopIntervalProb` (finitely supported). -/
theorem summable_closedLoopIntervalProb_terms (w v : ℕ → ℕ → ℝ) (pBarH : ℝ) (l : ℕ) :
    Summable (fun m : ℕ ↦ closedLoopIntervalCondProb w v m l * openHumanCountProb pBarH m) := by
  refine summable_of_ne_finset_zero (s := Finset.range l) fun m hm ↦ ?_
  simp only [Finset.mem_range, not_lt] at hm
  rw [closedLoopIntervalCondProb_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h, zero_mul]

/-- Finite-sum evaluation of `closedLoopIntervalProb w v pBarH l` over `Finset.range l`. -/
theorem closedLoopIntervalProb_eq_sum_range (w v : ℕ → ℕ → ℝ) (pBarH : ℝ) (l : ℕ) :
    closedLoopIntervalProb w v pBarH l =
      ∑ m ∈ Finset.range l, closedLoopIntervalCondProb w v m l * openHumanCountProb pBarH m := by
  rw [closedLoopIntervalProb_def]
  refine tsum_eq_sum fun m hm ↦ ?_
  simp only [Finset.mem_range, not_lt] at hm
  rw [closedLoopIntervalCondProb_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h, zero_mul]

/-- Nonnegativity of `closedLoopIntervalProb w v pBarH l`. -/
theorem closedLoopIntervalProb_nonneg {w v : ℕ → ℕ → ℝ} {pBarH : ℝ}
    (hw : ∀ m, 1 ≤ m → ∀ k, 0 ≤ w m k) (hv : ∀ m, 1 ≤ m → ∀ k, 0 ≤ v m k)
    (hp : pBarH ∈ Set.Icc 0 1) (l : ℕ) :
    0 ≤ closedLoopIntervalProb w v pBarH l := by
  rw [closedLoopIntervalProb_eq_sum_range]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact mul_nonneg (closedLoopIntervalCondProb_nonneg (hw m hm) (hv m hm) l)
      (openHumanCountProb_nonneg hp m)

/-- Support lower bound: `closedLoopIntervalProb w v pBarH l = 0` for `l < 3` when `v m 0 = 0`. -/
theorem closedLoopIntervalProb_zero_of_lt_three {w v : ℕ → ℕ → ℝ}
    (hv0 : ∀ m, 1 ≤ m → v m 0 = 0) (pBarH : ℝ) {l : ℕ} (hl : l < 3) :
    closedLoopIntervalProb w v pBarH l = 0 := by
  rw [closedLoopIntervalProb_eq_sum_range]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  simp only [Finset.mem_range] at hm
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · simp
  · obtain ⟨rfl, rfl⟩ : m = 1 ∧ l = 2 := by omega
    simp [closedLoopIntervalCondProb_def, hv0 1 le_rfl]

/-- Error-free HA and SH specialization (`pBarH = 0`, `w 1 = Pi.single 1 1`):
`closedLoopIntervalProb w v 0 (k + 2) = v 1 k` for `1 ≤ k`. -/
theorem closedLoopIntervalProb_errorFree {w v : ℕ → ℕ → ℝ}
    (hw1 : w 1 = Pi.single 1 1) {k : ℕ} (hk : 1 ≤ k) :
    closedLoopIntervalProb w v 0 (k + 2) = v 1 k := by
  rw [closedLoopIntervalProb_eq_sum_range, Finset.sum_eq_single 1]
  · rw [openHumanCountProb_errorFree.1, mul_one, closedLoopIntervalCondProb_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), show k + 2 - 1 = k + 1 by omega, hw1,
      Finset.sum_eq_single 1]
    · simp [show k + 1 - 1 = k by omega]
    · intro j _ hj1; simp [Pi.single_eq_of_ne hj1]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hnot
  · intro m _ hm1; rw [openHumanCountProb_errorFree.2 m hm1, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Normalization of `closedLoopIntervalProb` via Tonelli summation on `ℕ × ℕ`. -/
theorem hasSum_closedLoopIntervalProb_eq_one {w v : ℕ → ℕ → ℝ} {pBarH : ℝ}
    (hw0 : ∀ m, 1 ≤ m → w m 0 = 0) (hv0 : ∀ m, 1 ≤ m → v m 0 = 0)
    (hw_nonneg : ∀ m, 1 ≤ m → ∀ k, 0 ≤ w m k) (hv_nonneg : ∀ m, 1 ≤ m → ∀ k, 0 ≤ v m k)
    (hw_sum : ∀ m, 1 ≤ m → HasSum (w m) 1) (hv_sum : ∀ m, 1 ≤ m → HasSum (v m) 1)
    (hp0 : 0 ≤ pBarH) (hp1 : pBarH < 1) :
    HasSum (closedLoopIntervalProb w v pBarH) 1 := by
  let g : ℕ → ℕ → ℝ := fun m l ↦
    closedLoopIntervalCondProb w v m l * openHumanCountProb pBarH m
  have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ g p.1 p.2 := fun ⟨m, l⟩ ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [g]
    · exact mul_nonneg (closedLoopIntervalCondProb_nonneg (hw_nonneg m hm) (hv_nonneg m hm) l)
        (openHumanCountProb_nonneg ⟨hp0, hp1.le⟩ m)
  have hrow : ∀ m : ℕ, HasSum (g m) (openHumanCountProb pBarH m) := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [g, hasSum_zero]
    · simpa [g, one_mul] using
        (hasSum_closedLoopIntervalCondProb_eq_one (hw0 m hm) (hv0 m hm)
          (hw_nonneg m hm) (hv_nonneg m hm) (hw_sum m hm) (hv_sum m hm)).mul_right _
  have hm_sum := hasSum_openHumanCountProb_eq_one hp0 hp1
  have hg_sum : Summable (fun p : ℕ × ℕ ↦ g p.1 p.2) := by
    rw [summable_prod_of_nonneg hg_nonneg]
    exact ⟨fun m ↦ (hrow m).summable, hm_sum.summable.congr fun m ↦ (hrow m).tsum_eq.symm⟩
  have hswap : Summable (fun p : ℕ × ℕ ↦ g p.2 p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hg_sum
  have hcol : Summable (closedLoopIntervalProb w v pBarH) :=
    (summable_prod_of_nonneg (fun p ↦ hg_nonneg (p.2, p.1)) |>.mp hswap).2
  have htsum : ∑' l, closedLoopIntervalProb w v pBarH l = 1 := by
    have hcomm : (∑' m, ∑' l, g m l) = ∑' l, ∑' m, g m l :=
      (Summable.tsum_comm' (f := g) hg_sum (fun m ↦ (hrow m).summable)
        (fun l ↦ summable_closedLoopIntervalProb_terms w v pBarH l)).symm
    calc
      ∑' l, closedLoopIntervalProb w v pBarH l = ∑' l, ∑' m, g m l := rfl
      _ = ∑' m, ∑' l, g m l := hcomm.symm
      _ = ∑' m, openHumanCountProb pBarH m := tsum_congr fun m ↦ (hrow m).tsum_eq
      _ = 1 := hm_sum.tsum_eq
  exact htsum ▸ hcol.hasSum

/-! ### 5. Finite Mean and Exponential Moment Existence -/

private lemma sum_range_pow_mul_shDelayProb_le {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N)
    (hΘN0 : 0 ≤ Θ N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1) (hanti : AntitoneOn Θ (Set.Icc 1 N))
    {c : ℝ} (hc1 : 1 ≤ c) (hcΘ : c ^ N * Θ N < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, c ^ k * shDelayProb N Θ k ≤
      c ^ N * (1 - Θ N) / (1 - c ^ N * Θ N) := by
  have hw_nonneg := shDelayProb_nonneg_of_antitoneOn hN hΘN0 hΘ1 hanti
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have hQ : ∀ Q : ℕ, ∑ k ∈ Finset.range (Q * N + 1), c ^ k * shDelayProb N Θ k ≤
      ∑ q ∈ Finset.range Q, c ^ N * (1 - Θ N) * (c ^ N * Θ N) ^ q := by
    intro Q; induction Q with
    | zero => simp
    | succ Q ih =>
      have hle : Q * N + 1 ≤ (Q + 1) * N + 1 := by nlinarith
      rw [← Finset.sum_range_add_sum_Ico (f := fun k ↦ c ^ k * shDelayProb N Θ k) hle,
        Finset.sum_range_succ _ Q]
      refine add_le_add ih ?_
      calc
        ∑ k ∈ Finset.Ico (Q * N + 1) ((Q + 1) * N + 1), c ^ k * shDelayProb N Θ k
          ≤ ∑ k ∈ Finset.Ico (Q * N + 1) ((Q + 1) * N + 1),
              c ^ ((Q + 1) * N) * shDelayProb N Θ k :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hc1 (by simp only [Finset.mem_Ico] at hk; omega)) (hw_nonneg k)
        _ = c ^ ((Q + 1) * N) * ((Θ N) ^ Q * (1 - Θ N)) := by
            rw [← Finset.mul_sum]; congr 1
            have hbij : ∑ k ∈ Finset.Ico (Q * N + 1) ((Q + 1) * N + 1), shDelayProb N Θ k =
                ∑ r ∈ Finset.Icc 1 N, shDelayProb N Θ (Q * N + r) := by
              refine Finset.sum_bij (fun k _ ↦ k - Q * N) ?_ ?_ ?_ ?_
              · intro k hk; simp only [Finset.mem_Ico] at hk
                simp only [Finset.mem_Icc]; rw [Nat.add_mul, Nat.one_mul] at hk; omega
              · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
              · intro r hr; simp only [Finset.mem_Icc] at hr
                exact ⟨Q * N + r, Finset.mem_Ico.mpr ⟨by omega, by nlinarith⟩, by omega⟩
              · intro k hk; simp only [Finset.mem_Ico] at hk; congr 1; omega
            rw [hbij, shDelayProb_block_sum hN Θ Q]
        _ = c ^ N * (1 - Θ N) * (c ^ N * Θ N) ^ Q := by
            rw [Nat.add_mul, Nat.one_mul, pow_add, mul_pow]; ring
  have hn_le : n ≤ (n / N + 1) * N + 1 := by
    have := Nat.div_add_mod n N; have := Nat.mod_lt n hN; nlinarith
  have hr0 : 0 ≤ c ^ N * Θ N := mul_nonneg (pow_nonneg hc0 N) hΘN0
  have hgeom := (summable_geometric_of_lt_one hr0 hcΘ).sum_le_tsum (Finset.range (n / N + 1))
    fun q _ ↦ pow_nonneg hr0 q
  rw [(hasSum_geometric_of_lt_one hr0 hcΘ).tsum_eq] at hgeom
  calc
    ∑ k ∈ Finset.range n, c ^ k * shDelayProb N Θ k
      ≤ ∑ k ∈ Finset.range ((n / N + 1) * N + 1), c ^ k * shDelayProb N Θ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn_le)
          fun k _ _ ↦ mul_nonneg (pow_nonneg hc0 k) (hw_nonneg k)
    _ ≤ ∑ q ∈ Finset.range (n / N + 1), c ^ N * (1 - Θ N) * (c ^ N * Θ N) ^ q := hQ _
    _ = c ^ N * (1 - Θ N) * ∑ q ∈ Finset.range (n / N + 1), (c ^ N * Θ N) ^ q :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ c ^ N * (1 - Θ N) * (1 - c ^ N * Θ N)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom
          (mul_nonneg (pow_nonneg hc0 N) (sub_nonneg.mpr hΘN1.le))
    _ = c ^ N * (1 - Θ N) / (1 - c ^ N * Θ N) := (div_eq_mul_inv _ _).symm

/-- Exponential moment summability of `shDelayProb N Θ` when `1 ≤ c` and `c ^ N * Θ N < 1`. -/
theorem summable_pow_mul_shDelayProb {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N)
    (hΘN0 : 0 ≤ Θ N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1) (hanti : AntitoneOn Θ (Set.Icc 1 N))
    {c : ℝ} (hc1 : 1 ≤ c) (hcΘ : c ^ N * Θ N < 1) :
    Summable (fun k : ℕ ↦ c ^ k * shDelayProb N Θ k) :=
  summable_of_sum_range_le
    (fun k ↦ mul_nonneg (pow_nonneg (zero_le_one.trans hc1) k)
      (shDelayProb_nonneg_of_antitoneOn hN hΘN0 hΘ1 hanti k))
    (sum_range_pow_mul_shDelayProb_le hN hΘN0 hΘN1 hΘ1 hanti hc1 hcΘ)

private lemma nat_cast_le_inv_sub_mul_pow {c : ℝ} (hc : 1 < c) (k : ℕ) :
    (k : ℝ) ≤ (c - 1)⁻¹ * c ^ k := by
  have hbern : 1 + (k : ℝ) * (c - 1) ≤ c ^ k := one_add_mul_sub_le_pow (by linarith) k
  rw [le_inv_mul_iff₀ (sub_pos.mpr hc)]; linarith

/-- Finite mean of `shDelayProb N Θ`: `Summable (fun k ↦ (k : ℝ) * shDelayProb N Θ k)`. -/
theorem summable_nat_mul_shDelayProb {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N)
    (hΘN0 : 0 ≤ Θ N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti : AntitoneOn Θ (Set.Icc 1 N)) :
    Summable (fun k : ℕ ↦ (k : ℝ) * shDelayProb N Θ k) := by
  have hlim : ContinuousAt (fun c : ℝ ↦ c ^ N * Θ N) 1 :=
    ((continuous_pow N).mul continuous_const).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hlim (1 - Θ N) (sub_pos.mpr hΘN1)
  let c : ℝ := 1 + δ / 2
  have hc1 : 1 < c := by dsimp [c]; linarith
  have hcΘ : c ^ N * Θ N < 1 := by
    have hd := hδ (by
      rw [Real.dist_eq, show c - 1 = δ / 2 by dsimp [c]; ring, abs_of_pos (half_pos hδ_pos)]
      linarith)
    simp only [one_pow, one_mul, Real.dist_eq, abs_lt] at hd; linarith
  have hexp := summable_pow_mul_shDelayProb hN hΘN0 hΘN1 hΘ1 hanti hc1.le hcΘ
  have hw_nonneg := shDelayProb_nonneg_of_antitoneOn hN hΘN0 hΘ1 hanti
  exact Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hw_nonneg k))
    (fun k ↦ by
      calc
        (k : ℝ) * shDelayProb N Θ k ≤ ((c - 1)⁻¹ * c ^ k) * shDelayProb N Θ k :=
          mul_le_mul_of_nonneg_right (nat_cast_le_inv_sub_mul_pow hc1 k) (hw_nonneg k)
        _ = (c - 1)⁻¹ * (c ^ k * shDelayProb N Θ k) := mul_assoc _ _ _)
    (hexp.mul_left (c - 1)⁻¹)

/-- Exponential moment existence for `closedLoopIntervalProb`: under `0 ≤ pBarH < 1`, `Θ N < 1`,
and a finite-state Markovian lag chain, there exists `c > 1` with `∑' l, c ^ l * z_l < ∞`. -/
theorem summable_rpow_mul_closedLoopIntervalProb {S : Type*} [Fintype S]
    {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N) (hΘN0 : 0 ≤ Θ N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti : AntitoneOn Θ (Set.Icc 1 N))
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {v : S → ℝ} (hv : IsProbDist v) {lag : S → ℕ} (hlag : ∀ s, 1 ≤ lag s)
    {pBarH : ℝ} (hp0 : 0 ≤ pBarH) (hp1 : pBarH < 1) :
    ∃ c > (1 : ℝ), Summable (fun l : ℕ ↦
      c ^ l * closedLoopIntervalProb (shDelayConv (shDelayProb N Θ))
        (lagSumProb M v lag) pBarH l) := by
  have hne : Nonempty S := hv.nonempty
  obtain ⟨smax, _, hsmax⟩ := Finset.exists_max_image Finset.univ lag Finset.univ_nonempty
  let Lmax := lag smax
  let w := shDelayProb N Θ
  have hw0 : w 0 = 0 := shDelayProb_zero N Θ
  have hw_nonneg : ∀ k, 0 ≤ w k := shDelayProb_nonneg_of_antitoneOn hN hΘN0 hΘ1 hanti
  have hφ_cont : ContinuousAt
      (fun c : ℝ ↦ c ^ (Lmax + 1) * (c ^ N * (1 - Θ N) / (1 - c ^ N * Θ N)) * pBarH) 1 := by
    refine ContinuousAt.mul (ContinuousAt.mul (continuous_pow (Lmax + 1)).continuousAt ?_)
      continuousAt_const
    refine ContinuousAt.div ((continuous_pow N).mul continuous_const).continuousAt
      (continuous_const.sub ((continuous_pow N).mul continuous_const)).continuousAt ?_
    simp [sub_ne_zero, hΘN1.ne']
  have hφ_val : ((1 : ℝ) ^ (Lmax + 1) * ((1 : ℝ) ^ N * (1 - Θ N) / (1 - (1 : ℝ) ^ N * Θ N)) *
      pBarH) = pBarH := by simp [div_self (sub_ne_zero.mpr hΘN1.ne')]
  have hlim_cN : ContinuousAt (fun c : ℝ ↦ c ^ N * Θ N) 1 :=
    ((continuous_pow N).mul continuous_const).continuousAt
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.continuousAt_iff.mp hlim_cN (1 - Θ N) (sub_pos.mpr hΘN1)
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.continuousAt_iff.mp hφ_cont (1 - pBarH) (sub_pos.mpr hp1)
  let δ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
  let c : ℝ := 1 + δ
  have hc1 : 1 < c := by dsimp [c]; linarith
  have hc0 : 0 ≤ c := zero_le_one.trans hc1.le
  have hcΘ : c ^ N * Θ N < 1 := by
    have h := hB₁ (by
      rw [Real.dist_eq, show c - 1 = δ by dsimp [c]; ring, abs_of_pos hδ_pos]
      exact (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _))
    simp only [one_pow, one_mul, Real.dist_eq, abs_lt] at h; linarith
  have hφ_lt : c ^ (Lmax + 1) * (c ^ N * (1 - Θ N) / (1 - c ^ N * Θ N)) * pBarH < 1 := by
    have h := hB₂ (by
      rw [Real.dist_eq, show c - 1 = δ by dsimp [c]; ring, abs_of_pos hδ_pos]
      exact (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _))
    rw [hφ_val, Real.dist_eq, abs_lt] at h; linarith
  refine ⟨c, hc1, ?_⟩
  have hw_c : Summable (fun k ↦ c ^ k * w k) :=
    summable_pow_mul_shDelayProb hN hΘN0 hΘN1 hΘ1 hanti hc1.le hcΘ
  let Sw := ∑' k, c ^ k * w k
  have hSw_nonneg : 0 ≤ Sw := tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hc0 k) (hw_nonneg k)
  have hSw_le : Sw ≤ c ^ N * (1 - Θ N) / (1 - c ^ N * Θ N) :=
    Real.tsum_le_of_sum_range_le (fun k ↦ mul_nonneg (pow_nonneg hc0 k) (hw_nonneg k))
      (sum_range_pow_mul_shDelayProb_le hN hΘN0 hΘN1 hΘ1 hanti hc1.le hcΘ)
  have hconv_c : ∀ {m : ℕ}, 1 ≤ m → HasSum (fun k ↦ c ^ k * shDelayConv w m k) (Sw ^ m) := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => simpa [pow_one] using hw_c.hasSum
    | succ m hm ih =>
      have hc := hasSum_pow_cauchy_nat hc0 (shDelayConv_nonneg hw_nonneg m) hw_nonneg ih
        hw_c.hasSum
      rw [← pow_succ] at hc
      have hfun : (fun k ↦ c ^ k * shDelayConv w (m + 1) k) =
          fun k ↦ c ^ k * ∑ i ∈ Finset.range (k + 1), shDelayConv w m i * w (k - i) := by
        ext k; rw [shDelayConv_succ_eq_sum_range hw0 hm k]
      exact hfun ▸ hc
  have hlag_c : ∀ m : ℕ, 1 ≤ m → ∃ Sv : ℝ, Sv ≤ (c ^ Lmax) ^ m ∧
      HasSum (fun k ↦ c ^ k * lagSumProb M v lag m k) Sv := by
    intro m hm
    have hsupp : ∀ k ∉ Finset.range (m * Lmax + 1), c ^ k * lagSumProb M v lag m k = 0 := by
      intro k hk; simp only [Finset.mem_range, not_lt] at hk
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have hv_zero : lagSumProb M v lag (n + 1) k = 0 := by
        refine Finset.sum_eq_zero fun δ _ ↦ ite_eq_right_iff.mpr fun hsum ↦ ?_
        have hle : ∑ i : Fin (n + 1), lag (δ i) ≤ (n + 1) * Lmax := by
          simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
            hsmax (δ i) (Finset.mem_univ _)
        omega
      rw [hv_zero, mul_zero]
    refine ⟨∑ k ∈ Finset.range (m * Lmax + 1), c ^ k * lagSumProb M v lag m k, ?_,
      hasSum_sum_of_ne_finset_zero hsupp⟩
    calc
      ∑ k ∈ Finset.range (m * Lmax + 1), c ^ k * lagSumProb M v lag m k
        ≤ ∑ k ∈ Finset.range (m * Lmax + 1), c ^ (m * Lmax) * lagSumProb M v lag m k :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hc1.le (by simp only [Finset.mem_range] at hk; omega))
            (lagSumProb_nonneg hM.1 hv.nonneg lag m k)
      _ = c ^ (m * Lmax) * ∑ k ∈ Finset.range (m * Lmax + 1), lagSumProb M v lag m k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ c ^ (m * Lmax) * 1 := mul_le_mul_of_nonneg_left
          ((sum_lagSumProb_eq_one hM hv lag m).summable.sum_le_tsum _
            (fun k _ ↦ lagSumProb_nonneg hM.1 hv.nonneg lag m k) |>.trans_eq
            (sum_lagSumProb_eq_one hM hv lag m).tsum_eq) (pow_nonneg hc0 _)
      _ = (c ^ Lmax) ^ m := by rw [mul_one, mul_comm m Lmax, pow_mul]
  let wc := shDelayConv w
  let vc := lagSumProb M v lag
  let F : ℕ × ℕ → ℝ := fun p ↦
    c ^ p.2 * closedLoopIntervalCondProb wc vc p.1 p.2 * openHumanCountProb pBarH p.1
  have hF_nonneg : ∀ p : ℕ × ℕ, 0 ≤ F p := fun ⟨m, l⟩ ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [F]
    · exact mul_nonneg (mul_nonneg (pow_nonneg hc0 l)
        (closedLoopIntervalCondProb_nonneg (shDelayConv_nonneg hw_nonneg m)
          (lagSumProb_nonneg hM.1 hv.nonneg lag m) l))
        (openHumanCountProb_nonneg ⟨hp0, hp1.le⟩ m)
  have hF_row : ∀ m : ℕ, ∃ Sm : ℝ, Sm ≤ (c * Sw * c ^ Lmax) ^ m * openHumanCountProb pBarH m ∧
      HasSum (fun l ↦ F (m, l)) Sm := by
    intro m; rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, by simp, by simp [F, hasSum_zero]⟩
    · obtain ⟨Sv, hSv_le, hSv_sum⟩ := hlag_c m hm
      have hcond := hasSum_pow_closedLoopIntervalCondProb hc0 (shDelayConv_zero_of_lt hw0 hm)
        (lagSumProb_zero_of_lt M v hlag hm) (shDelayConv_nonneg hw_nonneg m)
        (lagSumProb_nonneg hM.1 hv.nonneg lag m) (hconv_c hm) hSv_sum
      refine ⟨c ^ m * (Sw ^ m * Sv) * openHumanCountProb pBarH m, ?_,
        hcond.mul_right (openHumanCountProb pBarH m)⟩
      refine mul_le_mul_of_nonneg_right ?_ (openHumanCountProb_nonneg ⟨hp0, hp1.le⟩ m)
      calc
        c ^ m * (Sw ^ m * Sv) ≤ c ^ m * (Sw ^ m * (c ^ Lmax) ^ m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSv_le (pow_nonneg hSw_nonneg m))
            (pow_nonneg hc0 m)
        _ = (c * Sw * c ^ Lmax) ^ m := by rw [mul_pow, mul_pow]; ring
  have hR_lt : |(c * Sw * c ^ Lmax) * pBarH| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    calc
      (c * Sw * c ^ Lmax) * pBarH
        ≤ (c * (c ^ N * (1 - Θ N) / (1 - c ^ N * Θ N)) * c ^ Lmax) * pBarH :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSw_le hc0)
              (pow_nonneg hc0 Lmax)) hp0
      _ = c ^ (Lmax + 1) * (c ^ N * (1 - Θ N) / (1 - c ^ N * Θ N)) * pBarH := by
          rw [pow_succ']; ring
      _ < 1 := hφ_lt
  have hF_summable : Summable F := by
    rw [summable_prod_of_nonneg hF_nonneg]
    refine ⟨fun m ↦ (hF_row m).choose_spec.2.summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun m ↦ tsum_nonneg fun l ↦ hF_nonneg (m, l))
      (fun m ↦ (hF_row m).choose_spec.2.tsum_eq ▸ (hF_row m).choose_spec.1)
      (summable_mul_openHumanCountProb_pow hR_lt)
  have hcol := (summable_prod_of_nonneg (fun p ↦ hF_nonneg (p.2, p.1)) |>.mp
    ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hF_summable)).2
  have hcol_eq : (fun l ↦ ∑' m, F (m, l)) =
      fun l ↦ c ^ l * closedLoopIntervalProb wc vc pBarH l := by
    ext l; dsimp [F]; simp_rw [mul_assoc, tsum_mul_left]; rfl
  exact hcol_eq ▸ hcol

/-- Finite mean of `closedLoopIntervalProb`: `∑' l, (l : ℝ) * z_l` is summable. -/
theorem summable_nat_mul_closedLoopIntervalProb {S : Type*} [Fintype S]
    {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N) (hΘN0 : 0 ≤ Θ N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti : AntitoneOn Θ (Set.Icc 1 N))
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {v : S → ℝ} (hv : IsProbDist v) {lag : S → ℕ} (hlag : ∀ s, 1 ≤ lag s)
    {pBarH : ℝ} (hp0 : 0 ≤ pBarH) (hp1 : pBarH < 1) :
    Summable (fun l : ℕ ↦ (l : ℝ) *
      closedLoopIntervalProb (shDelayConv (shDelayProb N Θ)) (lagSumProb M v lag) pBarH l) := by
  obtain ⟨c, hc1, hexp⟩ := summable_rpow_mul_closedLoopIntervalProb hN hΘN0 hΘN1 hΘ1 hanti hM hv
    hlag hp0 hp1
  let z := closedLoopIntervalProb (shDelayConv (shDelayProb N Θ)) (lagSumProb M v lag) pBarH
  have hz_nonneg : ∀ l : ℕ, 0 ≤ z l :=
    closedLoopIntervalProb_nonneg
      (fun m _ ↦ shDelayConv_nonneg (shDelayProb_nonneg_of_antitoneOn hN hΘN0 hΘ1 hanti) m)
      (fun m _ ↦ lagSumProb_nonneg hM.1 hv.nonneg lag m) ⟨hp0, hp1.le⟩
  exact Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (Nat.cast_nonneg l) (hz_nonneg l))
    (fun l ↦ by
      calc
        (l : ℝ) * z l ≤ ((c - 1)⁻¹ * c ^ l) * z l :=
          mul_le_mul_of_nonneg_right (nat_cast_le_inv_sub_mul_pow hc1 l) (hz_nonneg l)
        _ = (c - 1)⁻¹ * (c ^ l * z l) := mul_assoc _ _ _)
    (hexp.mul_left (c - 1)⁻¹)

private lemma hasSum_nat_mul_cauchy {f g : ℕ → ℝ} {μf μg : ℝ}
    (hf0 : ∀ k, 0 ≤ f k) (hg0 : ∀ k, 0 ≤ g k)
    (hf1 : HasSum f 1) (hg1 : HasSum g 1)
    (hf_mean : HasSum (fun k : ℕ ↦ (k : ℝ) * f k) μf)
    (hg_mean : HasSum (fun k : ℕ ↦ (k : ℝ) * g k) μg) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * ∑ i ∈ Finset.range (k + 1), f i * g (k - i)) (μf + μg) := by
  have h1 := hasSum_pow_cauchy_nat zero_le_one
    (fun i : ℕ ↦ mul_nonneg (Nat.cast_nonneg i) (hf0 i))
    hg0 (by simpa using hf_mean) (by simpa using hg1)
  have h2 := hasSum_pow_cauchy_nat zero_le_one hf0
    (fun j : ℕ ↦ mul_nonneg (Nat.cast_nonneg j) (hg0 j))
    (by simpa using hf1) (by simpa using hg_mean)
  have hsum : μf * 1 + 1 * μg = μf + μg := by ring
  have hfun :
      (fun k : ℕ ↦
        (1 : ℝ) ^ k * ∑ i ∈ Finset.range (k + 1), ((i : ℝ) * f i) * g (k - i) +
          (1 : ℝ) ^ k * ∑ i ∈ Finset.range (k + 1), f i * (((k - i : ℕ) : ℝ) * g (k - i))) =
        fun k : ℕ ↦ (k : ℝ) * ∑ i ∈ Finset.range (k + 1), f i * g (k - i) := by
    ext k
    simp only [one_pow, one_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : (i : ℝ) + ((k - i : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hi)
    linear_combination f i * g (k - i) * hik
  rw [← hsum, ← hfun]
  exact h1.add h2

private lemma hasSum_nat_mul_shDelayConv {w : ℕ → ℝ} {μw : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hw0 : w 0 = 0) (hw_nonneg : ∀ k, 0 ≤ w k) (hw1 : HasSum w 1)
    (hw_mean : HasSum (fun k : ℕ ↦ (k : ℝ) * w k) μw) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * shDelayConv w m k) ((m : ℝ) * μw) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simpa [Nat.cast_one, one_mul] using hw_mean
  | succ m hm ih =>
    have hc := hasSum_nat_mul_cauchy (shDelayConv_nonneg hw_nonneg m) hw_nonneg
      (hasSum_shDelayConv_eq_one hm hw0 hw_nonneg hw1) hw1 ih hw_mean
    have hfun : (fun k : ℕ ↦ (k : ℝ) * shDelayConv w (m + 1) k) =
        fun k : ℕ ↦ (k : ℝ) * ∑ i ∈ Finset.range (k + 1), shDelayConv w m i * w (k - i) := by
      ext k; rw [shDelayConv_succ_eq_sum_range hw0 hm k]
    have hcast : (m : ℝ) * μw + μw = ((m + 1 : ℕ) : ℝ) * μw := by
      rw [Nat.cast_succ]; ring
    rw [hfun, ← hcast]
    exact hc

private lemma hasSum_nat_mul_closedLoopIntervalCondProb {wc vc : ℕ → ℕ → ℝ} {m : ℕ} {μw μv : ℝ}
    (hw0 : wc m 0 = 0) (hv0 : vc m 0 = 0)
    (hw_nonneg : ∀ k, 0 ≤ wc m k) (hv_nonneg : ∀ k, 0 ≤ vc m k)
    (hw1 : HasSum (wc m) 1) (hv1 : HasSum (vc m) 1)
    (hw_mean : HasSum (fun k : ℕ ↦ (k : ℝ) * wc m k) μw)
    (hv_mean : HasSum (fun k : ℕ ↦ (k : ℝ) * vc m k) μv) :
    HasSum (fun l : ℕ ↦ (l : ℝ) * closedLoopIntervalCondProb wc vc m l) (μw + μv + (m : ℝ)) := by
  let c : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (k + 1), wc m i * vc m (k - i)
  have hc1 : HasSum c 1 := hasSum_cauchy_nat hw_nonneg hv_nonneg hw1 hv1
  have hc_mean : HasSum (fun k : ℕ ↦ (k : ℝ) * c k) (μw + μv) :=
    hasSum_nat_mul_cauchy hw_nonneg hv_nonneg hw1 hv1 hw_mean hv_mean
  have hshift_all : HasSum (fun k : ℕ ↦ ((k + m : ℕ) : ℝ) * c k) (μw + μv + (m : ℝ)) := by
    have hadd := hc_mean.add (hc1.mul_left (m : ℝ))
    rw [mul_one] at hadd
    have hfun : (fun k : ℕ ↦ (k : ℝ) * c k + (m : ℝ) * c k) =
        fun k : ℕ ↦ ((k + m : ℕ) : ℝ) * c k := by
      ext k; rw [Nat.cast_add]; ring
    rwa [hfun] at hadd
  rw [← hasSum_nat_add_iff' 1] at hshift_all
  have hc0 : (∑ j ∈ Finset.range 1, ((j + m : ℕ) : ℝ) * c j) = 0 := by
    simp [c, hv0]
  rw [hc0, sub_zero] at hshift_all
  rw [← hasSum_nat_add_iff' (m + 1)]
  have hpref :
      (∑ l ∈ Finset.range (m + 1), (l : ℝ) * closedLoopIntervalCondProb wc vc m l) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    simp only [Finset.mem_range] at hl
    rw [closedLoopIntervalCondProb_def, ite_eq_left_iff.mpr (by omega), mul_zero]
  rw [hpref, sub_zero]
  have hshift_fun :
      (fun n : ℕ ↦ ((n + 1 + m : ℕ) : ℝ) * c (n + 1)) =
        fun n : ℕ ↦ ((n + (m + 1) : ℕ) : ℝ) * closedLoopIntervalCondProb wc vc m (n + (m + 1)) := by
    ext n
    rw [closedLoopIntervalCondProb_def, ite_eq_right_iff.mpr (by omega),
      show n + (m + 1) - m = n + 1 by omega, show n + (m + 1) = n + 1 + m by omega]
    dsimp [c]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), hw0, zero_mul, zero_add]
    have hIco : Finset.Ico 1 (n + 1 + 1) = Finset.Icc 1 (n + 1) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco]
  rwa [← hshift_fun]

private lemma sum_pathWeight_marginal_eq {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} {v : S → ℝ}
    (hM : IsStochasticMatrix M) (hstat : IsStationaryMeasure M v) :
    ∀ (n : ℕ) (i : Fin (n + 1)) (s : S),
      (∑ δ : Fin (n + 1) → S,
        if δ i = s then v (δ 0) * ∏ j : Fin n, M (δ j.castSucc) (δ j.succ) else 0) = v s
  | 0, i, s => by
    fin_cases i
    simp only [Fin.zero_eta, Fin.prod_univ_zero, mul_one]
    exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _
      (fun s' : S ↦ if s' = s then v s' else 0) fun _ ↦ rfl).trans (by simp)
  | n + 1, i, s => by
    let e : (S × (Fin (n + 1) → S)) ≃ (Fin (n + 2) → S) := Fin.snocEquiv fun _ ↦ S
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    have hpath : ∀ (sLast : S) (p : Fin (n + 1) → S),
        v (e (sLast, p) 0) * ∏ j : Fin (n + 1), M (e (sLast, p) j.castSucc) (e (sLast, p) j.succ) =
          (v (p 0) * ∏ j : Fin n, M (p j.castSucc) (p j.succ)) * M (p (Fin.last n)) sLast := by
      intro sLast p
      have h0 : e (sLast, p) 0 = p 0 :=
        Fin.snoc_castSucc (α := fun _ : Fin (n + 2) ↦ S) sLast p (0 : Fin (n + 1))
      rw [h0, Fin.prod_univ_castSucc, ← mul_assoc]
      congr 1
      · congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        change M (Fin.snoc (α := fun _ ↦ S) p sLast j.castSucc.castSucc)
          (Fin.snoc (α := fun _ ↦ S) p sLast j.castSucc.succ) = M (p j.castSucc) (p j.succ)
        rw [Fin.snoc_castSucc (α := fun _ ↦ S) sLast p, ← Fin.castSucc_succ,
          Fin.snoc_castSucc (α := fun _ ↦ S) sLast p]
      · change M (Fin.snoc (α := fun _ ↦ S) p sLast (Fin.last n).castSucc)
          (Fin.snoc (α := fun _ ↦ S) p sLast (Fin.last n).succ) = M (p (Fin.last n)) sLast
        rw [Fin.snoc_castSucc (α := fun _ ↦ S) sLast p, Fin.succ_last,
          Fin.snoc_last (α := fun _ ↦ S) sLast p]
    refine Fin.lastCases ?_ ?_ i
    · have hlast : ∀ (sLast : S) (p : Fin (n + 1) → S), e (sLast, p) (Fin.last (n + 1)) = sLast :=
        fun sLast p ↦ Fin.snoc_last (α := fun _ : Fin (n + 2) ↦ S) sLast p
      simp_rw [hlast, hpath]
      have hinner : ∀ p : Fin (n + 1) → S,
          (∑ sLast : S, if sLast = s then
            (v (p 0) * ∏ j : Fin n, M (p j.castSucc) (p j.succ)) * M (p (Fin.last n)) sLast
          else 0) =
            (v (p 0) * ∏ j : Fin n, M (p j.castSucc) (p j.succ)) * M (p (Fin.last n)) s := by
        intro p; simp
      simp_rw [hinner]
      calc
        ∑ p : Fin (n + 1) → S,
            (v (p 0) * ∏ j : Fin n, M (p j.castSucc) (p j.succ)) * M (p (Fin.last n)) s
          = ∑ p : Fin (n + 1) → S, ∑ s' : S,
              if p (Fin.last n) = s' then
                (v (p 0) * ∏ j : Fin n, M (p j.castSucc) (p j.succ)) * M s' s
              else 0 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp
        _ = ∑ s' : S, (∑ p : Fin (n + 1) → S,
              if p (Fin.last n) = s' then
                v (p 0) * ∏ j : Fin n, M (p j.castSucc) (p j.succ)
              else 0) * M s' s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            split_ifs <;> ring
        _ = ∑ s' : S, v s' * M s' s := by
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [sum_pathWeight_marginal_eq hM hstat n (Fin.last n) s']
        _ = v s := congrFun ((isStationaryMeasure_iff M v).mp hstat) s
    · intro k
      have hk : ∀ (sLast : S) (p : Fin (n + 1) → S), e (sLast, p) k.castSucc = p k :=
        fun sLast p ↦ Fin.snoc_castSucc (α := fun _ : Fin (n + 2) ↦ S) sLast p k
      simp_rw [hk, hpath]
      have hinner : ∀ p : Fin (n + 1) → S,
          (∑ sLast : S, if p k = s then
            (v (p 0) * ∏ j : Fin n, M (p j.castSucc) (p j.succ)) * M (p (Fin.last n)) sLast
          else 0) =
            if p k = s then v (p 0) * ∏ j : Fin n, M (p j.castSucc) (p j.succ) else 0 := by
        intro p
        by_cases hpk : p k = s
        · simp [hpk, ← Finset.mul_sum, hM.2 (p (Fin.last n))]
        · simp [hpk]
      simp_rw [hinner]
      exact sum_pathWeight_marginal_eq hM hstat n k s

private lemma hasSum_nat_mul_lagSumProb {S : Type*} [Fintype S]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {v : S → ℝ} (hv : IsProbDist v) (hstat : IsStationaryMeasure M v)
    (lag : S → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * lagSumProb M v lag m k)
      ((m : ℝ) * ∑ s : S, (lag s : ℝ) * v s) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hne : Nonempty S := hv.nonempty
  obtain ⟨smax, _, hsmax⟩ := Finset.exists_max_image Finset.univ lag Finset.univ_nonempty
  let K := (n + 1) * lag smax
  have hle_K : ∀ δ : Fin (n + 1) → S, ∑ i : Fin (n + 1), lag (δ i) ≤ K := fun δ ↦ by
    simpa [K] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      hsmax (δ i) (Finset.mem_univ _)
  have hvan : ∀ k ∉ Finset.range (K + 1), (k : ℝ) * lagSumProb M v lag (n + 1) k = 0 := by
    intro k hk; simp only [Finset.mem_range, not_lt] at hk
    have hv0 : lagSumProb M v lag (n + 1) k = 0 := by
      refine Finset.sum_eq_zero fun δ _ ↦ ite_eq_right_iff.mpr fun hsum ↦ ?_
      have := hle_K δ; omega
    rw [hv0, mul_zero]
  have htot : (∑ k ∈ Finset.range (K + 1), (k : ℝ) * lagSumProb M v lag (n + 1) k) =
      ((n + 1 : ℕ) : ℝ) * ∑ s : S, (lag s : ℝ) * v s := by
    simp only [lagSumProb, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ δ : Fin (n + 1) → S,
        (∑ k ∈ Finset.range (K + 1),
          (k : ℝ) * if (∑ i : Fin (n + 1), lag (δ i)) = k then
            v (δ 0) * ∏ j : Fin n, M (δ j.castSucc) (δ j.succ)
          else 0) =
          (∑ i : Fin (n + 1), (lag (δ i) : ℝ)) *
            (v (δ 0) * ∏ j : Fin n, M (δ j.castSucc) (δ j.succ)) := fun δ ↦ by
      have hite : ∀ k : ℕ,
          (k : ℝ) * (if (∑ i : Fin (n + 1), lag (δ i)) = k then
            v (δ 0) * ∏ j : Fin n, M (δ j.castSucc) (δ j.succ)
          else 0) =
          if (∑ i : Fin (n + 1), lag (δ i)) = k then
            (k : ℝ) * (v (δ 0) * ∏ j : Fin n, M (δ j.castSucc) (δ j.succ))
          else 0 := fun k ↦ by split_ifs <;> ring
      simp_rw [hite, Finset.sum_ite_eq]
      rw [ite_eq_left_iff.mpr fun hnot ↦
        absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_K δ))) hnot, Nat.cast_sum]
    have hsum1 :
        (∑ δ : Fin (n + 1) → S,
          (∑ i : Fin (n + 1), (lag (δ i) : ℝ)) *
            (v (δ 0) * ∏ j : Fin n, M (δ j.castSucc) (δ j.succ))) =
          ∑ i : Fin (n + 1), ∑ δ : Fin (n + 1) → S,
            (lag (δ i) : ℝ) * (v (δ 0) * ∏ j : Fin n, M (δ j.castSucc) (δ j.succ)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun δ _ ↦ hinner δ, hsum1]
    have hcoord : ∀ i : Fin (n + 1),
        (∑ δ : Fin (n + 1) → S,
          (lag (δ i) : ℝ) * (v (δ 0) * ∏ j : Fin n, M (δ j.castSucc) (δ j.succ))) =
          ∑ s : S, (lag s : ℝ) * v s := by
      intro i
      calc
        ∑ δ : Fin (n + 1) → S,
            (lag (δ i) : ℝ) * (v (δ 0) * ∏ j : Fin n, M (δ j.castSucc) (δ j.succ))
          = ∑ δ : Fin (n + 1) → S, ∑ s : S,
              if δ i = s then
                (lag s : ℝ) * (v (δ 0) * ∏ j : Fin n, M (δ j.castSucc) (δ j.succ))
              else 0 := by
            refine Finset.sum_congr rfl fun δ _ ↦ ?_
            simp
        _ = ∑ s : S, (lag s : ℝ) * (∑ δ : Fin (n + 1) → S,
              if δ i = s then v (δ 0) * ∏ j : Fin n, M (δ j.castSucc) (δ j.succ) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun δ _ ↦ ?_
            split_ifs <;> ring
        _ = ∑ s : S, (lag s : ℝ) * v s := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [sum_pathWeight_marginal_eq hM hstat n i s]
    rw [Finset.sum_congr rfl fun i _ ↦ hcoord i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
  exact htot ▸ hasSum_sum_of_ne_finset_zero hvan

/-- Expected cycle length between consecutive closed human control loops (Wald's cycle-mean
formula): $\mathbb{E}[L] = (\mathbb{E}[\tau_{SH}] + \mathbb{E}[\tau_H] + 1) / (1 - \bar{p}_H)$
under stationary Markovian human lags and $0 \le \bar{p}_H < 1$. -/
theorem tsum_nat_mul_closedLoopIntervalProb {S : Type*} [Fintype S]
    {N : ℕ} {Θ : ℕ → ℝ} (hN : 1 ≤ N) (hΘN0 : 0 ≤ Θ N) (hΘN1 : Θ N < 1) (hΘ1 : Θ 1 ≤ 1)
    (hanti : AntitoneOn Θ (Set.Icc 1 N))
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {v : S → ℝ} (hv : IsProbDist v) (hstat : IsStationaryMeasure M v)
    {lag : S → ℕ} (hlag : ∀ s, 1 ≤ lag s)
    {pBarH : ℝ} (hp0 : 0 ≤ pBarH) (hp1 : pBarH < 1) :
    (∑' l : ℕ, (l : ℝ) *
      closedLoopIntervalProb (shDelayConv (shDelayProb N Θ)) (lagSumProb M v lag) pBarH l) =
      ((∑' k : ℕ, (k : ℝ) * shDelayProb N Θ k) + (∑ s : S, (lag s : ℝ) * v s) + 1) /
        (1 - pBarH) := by
  let w := shDelayProb N Θ
  let wc := shDelayConv w
  let vc := lagSumProb M v lag
  let μSH := ∑' k : ℕ, (k : ℝ) * w k
  let μH := ∑ s : S, (lag s : ℝ) * v s
  have hw0 : w 0 = 0 := shDelayProb_zero N Θ
  have hw_nonneg : ∀ k, 0 ≤ w k := shDelayProb_nonneg_of_antitoneOn hN hΘN0 hΘ1 hanti
  have hw1 : HasSum w 1 := hasSum_shDelayProb_eq_one hN hΘN0 hΘN1 hΘ1 hanti
  have hw_mean : HasSum (fun k : ℕ ↦ (k : ℝ) * w k) μSH :=
    (summable_nat_mul_shDelayProb hN hΘN0 hΘN1 hΘ1 hanti).hasSum
  let F : ℕ × ℕ → ℝ := fun p ↦
    (p.2 : ℝ) * closedLoopIntervalCondProb wc vc p.1 p.2 * openHumanCountProb pBarH p.1
  have hF_nonneg : ∀ p : ℕ × ℕ, 0 ≤ F p := fun ⟨m, l⟩ ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [F]
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg l)
        (closedLoopIntervalCondProb_nonneg (shDelayConv_nonneg hw_nonneg m)
          (lagSumProb_nonneg hM.1 hv.nonneg lag m) l))
        (openHumanCountProb_nonneg ⟨hp0, hp1.le⟩ m)
  have hF_row : ∀ m : ℕ,
      HasSum (fun l ↦ F (m, l)) ((μSH + μH + 1) * ((m : ℝ) * openHumanCountProb pBarH m)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [F, hasSum_zero]
    · have hcond :
          HasSum (fun l : ℕ ↦ (l : ℝ) * closedLoopIntervalCondProb wc vc m l)
            ((m : ℝ) * μSH + (m : ℝ) * μH + (m : ℝ)) :=
        hasSum_nat_mul_closedLoopIntervalCondProb
          (shDelayConv_zero_of_lt hw0 hm) (lagSumProb_zero_of_lt M v hlag hm)
          (shDelayConv_nonneg hw_nonneg m) (lagSumProb_nonneg hM.1 hv.nonneg lag m)
          (hasSum_shDelayConv_eq_one hm hw0 hw_nonneg hw1) (sum_lagSumProb_eq_one hM hv lag m)
          (hasSum_nat_mul_shDelayConv hm hw0 hw_nonneg hw1 hw_mean)
          (hasSum_nat_mul_lagSumProb hM hv hstat lag hm)
      have hmul := hcond.mul_right (openHumanCountProb pBarH m)
      have hval : ((m : ℝ) * μSH + (m : ℝ) * μH + (m : ℝ)) * openHumanCountProb pBarH m =
          (μSH + μH + 1) * ((m : ℝ) * openHumanCountProb pBarH m) := by ring
      rwa [hval] at hmul
  have hm_row_sum :
      HasSum (fun m : ℕ ↦ (μSH + μH + 1) * ((m : ℝ) * openHumanCountProb pBarH m))
        ((μSH + μH + 1) * (1 / (1 - pBarH))) :=
    (hasSum_nat_mul_openHumanCountProb hp0 hp1).mul_left (μSH + μH + 1)
  have hF_summable : Summable F := by
    rw [summable_prod_of_nonneg hF_nonneg]
    exact ⟨fun m ↦ (hF_row m).summable, hm_row_sum.summable.congr fun m ↦ (hF_row m).tsum_eq.symm⟩
  have hcol_summable : ∀ l : ℕ, Summable (fun m ↦ F (m, l)) := fun l ↦ by
    have hfun : (fun m ↦ F (m, l)) =
        fun m ↦ (l : ℝ) * (closedLoopIntervalCondProb wc vc m l * openHumanCountProb pBarH m) := by
      ext m; dsimp [F]; ring
    rw [hfun]
    exact (summable_closedLoopIntervalProb_terms wc vc pBarH l).mul_left (l : ℝ)
  calc
    ∑' l : ℕ, (l : ℝ) * closedLoopIntervalProb wc vc pBarH l
      = ∑' l : ℕ, ∑' m : ℕ, F (m, l) :=
        tsum_congr fun l ↦ by dsimp [F, closedLoopIntervalProb]; simp_rw [mul_assoc, tsum_mul_left]
    _ = ∑' m : ℕ, ∑' l : ℕ, F (m, l) :=
        Summable.tsum_comm' (f := fun m l ↦ F (m, l)) hF_summable
          (fun m ↦ (hF_row m).summable) hcol_summable
    _ = ∑' m : ℕ, (μSH + μH + 1) * ((m : ℝ) * openHumanCountProb pBarH m) :=
        tsum_congr fun m ↦ (hF_row m).tsum_eq
    _ = (μSH + μH + 1) * (1 / (1 - pBarH)) := hm_row_sum.tsum_eq
    _ = (μSH + μH + 1) / (1 - pBarH) := mul_one_div _ _

end CycleLengthDistributions

end Papers.arxiv_2410_14153
