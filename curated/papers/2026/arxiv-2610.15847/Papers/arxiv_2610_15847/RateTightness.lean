module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirreza Zamani, Parastoo Sadeghi, Mikael
   Skoglund, "Residual-Information Generalization Bounds Under Selective Privacy: Extended
   Version", arXiv:2610.15847 (v1), https://arxiv.org/abs/2610.15847v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15847.Achievability
public import PaperLib.Combinatorics.Enumerative.CentralBinomial

/-!
# Noisy-Majority Rate Tightness of Selective-Privacy Generalization Bounds

This module formalizes Proposition 3 (rate tightness of the selective-privacy and individual-sample
generalization bounds via the noisy-majority learner on odd-length i.i.d. Rademacher samples) from
Section III and Appendix K of Amirreza Zamani, Parastoo Sadeghi, and Mikael Skoglund,
*"Residual-Information Generalization Bounds Under Selective Privacy: Extended Version"*
(`arXiv:2610.15847v1`), under standard Lean axioms.

## Main declarations

- `binarySymInfo`, `binarySymInfo_def`, `binarySymInfo_zero`, `binarySymInfo_one`,
  `binarySymInfo_neg_one`, `binarySymInfo_neg`, `binarySymInfo_eq_log_two_sub_binEntropy`,
  `binarySymInfo_eq_log_two_sub_binEntropy_add`, `binarySymInfo_nonneg`, `binarySymInfo_le_log_two`,
  `binarySymInfo_sub_half_sq_bounds`, `tendsto_binarySymInfo_div_sq`,
  `tendsto_sqrt_binarySymInfo_div_two`: binary symmetric channel information $d(\eta)$ and its
  quadratic Taylor asymptotics near $0$.
- `boolSign`, `majoritySum`, `majorityBit`, `zeroOneLoss`, `isSubgaussianLoss_zeroOneLoss`,
  `noisyMajority`: Rademacher sign coding, majority vote, binary $0$-$1$ mismatch loss, and the
  noisy-majority learner on canonical `InformationTheory.uniformBoolMeasure`.
- `map_majorityBit_eq_uniformBoolMeasure`, `map_noisyMajority_eq_uniformBoolMeasure`,
  `prop_gen_tight_mutualInfo_eq`, `prop_gen_tight_expected_genError_eq`,
  `prop_gen_tight_main_bound_rhs`, `prop_gen_tight_coord_corr_eq`,
  `prop_gen_tight_coord_mutualInfo_eq`, `prop_gen_tight_individual_bound_rhs`: exact finite-$n$
  mutual-information, generalization-gap, and coordinatewise-correlation identities.
- `integral_abs_majoritySum_eq_centralBinom`, `tendsto_expected_abs_majoritySum_div_sqrt`: exact
  closed form $\mathbb{E}|S_{2m+1}| = \frac{2m+1}{4^m}\binom{2m}{m}$ and its Wallis asymptotic
  $\mathbb{E}|S_{2m+1}| / \sqrt{2(2m+1)/\pi} \to 1$.
- `prop_gen_tight_tendsto_div_sqrt_pi`, `prop_gen_tight_tendsto_div_main_bound`,
  `prop_gen_tight_individual_tendsto_one`: end-to-end asymptotic rate tightness of Theorems 1 and 4
  for the noisy-majority learner (Proposition 3).

## Source correspondence

- `\label{prop:gen-tight}`, `\label{eq:noisy-majority}`–`\label{eq:rate-tight}`,
  `\label{eq:app-majority-asymptotics}`: all declarations below.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set Filter

namespace Papers.arxiv_2610_15847

section BinarySymInfo

/-- Binary symmetric channel information function
$d(\eta) = \frac{1 + \eta}{2} \log(1 + \eta) + \frac{1 - \eta}{2} \log(1 - \eta)$. -/
def binarySymInfo (η : ℝ) : ℝ :=
  (1 + η) / 2 * Real.log (1 + η) + (1 - η) / 2 * Real.log (1 - η)

/-- Definitional unfolding of `binarySymInfo`. -/
theorem binarySymInfo_def (η : ℝ) :
    binarySymInfo η = (1 + η) / 2 * Real.log (1 + η) + (1 - η) / 2 * Real.log (1 - η) := by
  unfold binarySymInfo; rfl

/-- At zero correlation, $d(0) = 0$. -/
@[simp, grind =] theorem binarySymInfo_zero : binarySymInfo 0 = 0 := by simp [binarySymInfo_def]

/-- At unit correlation, $d(1) = \log 2$. -/
@[simp, grind =] theorem binarySymInfo_one : binarySymInfo 1 = Real.log 2 := by
  rw [binarySymInfo_def]; norm_num

/-- At negative unit correlation, $d(-1) = \log 2$. -/
@[grind =] theorem binarySymInfo_neg_one : binarySymInfo (-1) = Real.log 2 := by
  rw [binarySymInfo_def]; norm_num

/-- Symmetry of $d(\eta)$: $d(-\eta) = d(\eta)$. -/
@[simp, grind =] theorem binarySymInfo_neg (η : ℝ) : binarySymInfo (-η) = binarySymInfo η := by
  rw [binarySymInfo_def, binarySymInfo_def, show 1 + -η = 1 - η by ring,
    show 1 - -η = 1 + η by ring, add_comm]

/-- For $\eta \in [-1, 1]$, $d(\eta) = \log 2 - h_2((1 - \eta) / 2)$. -/
theorem binarySymInfo_eq_log_two_sub_binEntropy {η : ℝ} (h₁ : -1 ≤ η) (h₂ : η ≤ 1) :
    binarySymInfo η = Real.log 2 - Real.binEntropy ((1 - η) / 2) := by
  rcases eq_or_lt_of_le h₁ with rfl | h₁'
  · norm_num [Real.binEntropy_one]
  rcases eq_or_lt_of_le h₂ with rfl | h₂'
  · norm_num [Real.binEntropy_zero]
  have hp : 0 < 1 - η := by linarith
  have hq : 0 < 1 + η := by linarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show 1 - (1 - η) / 2 = (1 + η) / 2 by ring, Real.negMulLog, Real.negMulLog,
    Real.log_div hp.ne' two_ne_zero, Real.log_div hq.ne' two_ne_zero, binarySymInfo_def]; ring

/-- Also $d(\eta) = \log 2 - h_2((1 + \eta) / 2)$ for $\eta \in [-1, 1]$. -/
theorem binarySymInfo_eq_log_two_sub_binEntropy_add {η : ℝ} (h₁ : -1 ≤ η) (h₂ : η ≤ 1) :
    binarySymInfo η = Real.log 2 - Real.binEntropy ((1 + η) / 2) := by
  rw [← binarySymInfo_neg, binarySymInfo_eq_log_two_sub_binEntropy (by linarith) (by linarith)]
  congr 2; ring

/-- Nonnegativity of $d(\eta)$ on $[-1, 1]$. -/
theorem binarySymInfo_nonneg {η : ℝ} (h₁ : -1 ≤ η) (h₂ : η ≤ 1) : 0 ≤ binarySymInfo η := by
  rw [binarySymInfo_eq_log_two_sub_binEntropy h₁ h₂]
  linarith [Real.binEntropy_le_log_two (p := (1 - η) / 2)]

/-- Upper bound $d(\eta) \le \log 2$ on $[-1, 1]$. -/
theorem binarySymInfo_le_log_two {η : ℝ} (h₁ : -1 ≤ η) (h₂ : η ≤ 1) :
    binarySymInfo η ≤ Real.log 2 := by
  rw [binarySymInfo_eq_log_two_sub_binEntropy h₁ h₂]
  linarith [Real.binEntropy_nonneg (p := (1 - η) / 2) (by linarith) (by linarith)]

private lemma hasDerivAt_binarySymInfo {η : ℝ} (h₁ : -1 < η) (h₂ : η < 1) :
    HasDerivAt binarySymInfo ((Real.log (1 + η) - Real.log (1 - η)) / 2) η := by
  have hp : 1 + η ≠ 0 := by linarith
  have hq : 1 - η ≠ 0 := by linarith
  have hd1 := ((hasDerivAt_id η).const_add 1).div_const (2 : ℝ)
  have hd2 := ((hasDerivAt_id η).const_add 1).log hp
  have hd3 := ((hasDerivAt_id η).const_sub 1).div_const (2 : ℝ)
  have hd4 := ((hasDerivAt_id η).const_sub 1).log hq
  have h : HasDerivAt binarySymInfo
      (1 / 2 * Real.log (1 + η) + (1 + η) / 2 * (1 / (1 + η)) +
        (-1 / 2 * Real.log (1 - η) + (1 - η) / 2 * (-1 / (1 - η)))) η :=
    (hd1.mul hd2).add (hd3.mul hd4)
  rw [show 1 / 2 * Real.log (1 + η) + (1 + η) / 2 * (1 / (1 + η)) +
      (-1 / 2 * Real.log (1 - η) + (1 - η) / 2 * (-1 / (1 - η))) =
      (Real.log (1 + η) - Real.log (1 - η)) / 2 by field_simp; ring] at h
  exact h

private lemma hasDerivAt_binarySymInfo_deriv {η : ℝ} (h₁ : -1 < η) (h₂ : η < 1) :
    HasDerivAt (fun x : ℝ ↦ (Real.log (1 + x) - Real.log (1 - x)) / 2) ((1 - η ^ 2)⁻¹) η := by
  have hp : 1 + η ≠ 0 := by linarith
  have hq : 1 - η ≠ 0 := by linarith
  have hsub : 1 - η ^ 2 ≠ 0 := by nlinarith
  have hd1 := ((hasDerivAt_id η).const_add 1).log hp
  have hd2 := ((hasDerivAt_id η).const_sub 1).log hq
  have h : HasDerivAt (fun x : ℝ ↦ (Real.log (1 + x) - Real.log (1 - x)) / 2)
      ((1 / (1 + η) - -1 / (1 - η)) / 2) η := (hd1.sub hd2).div_const (2 : ℝ)
  rw [show (1 / (1 + η) - -1 / (1 - η)) / 2 = (1 - η ^ 2)⁻¹ by field_simp; ring] at h
  exact h

private lemma le_of_hasDerivAt_nonneg_on_Icc {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 (1 / 2)))
    (hd : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 ≤ f' x) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    f 0 ≤ f x := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hf ?_ ?_ ⟨le_rfl, by norm_num⟩
    ⟨hx0, hx1⟩ hx0
  · intro y hy; rw [interior_Icc] at hy; exact (hd y hy).differentiableAt.differentiableWithinAt
  · intro y hy; rw [interior_Icc] at hy; rw [(hd y hy).deriv]; exact hnn y hy

/-- Fourth-order sandwich on $[-1/2, 1/2]$:
$\eta^2 / 2 \le d(\eta) \le \eta^2 / 2 + \eta^4 / 6$. -/
theorem binarySymInfo_sub_half_sq_bounds {η : ℝ} (h₁ : -(1 / 2 : ℝ) ≤ η) (h₂ : η ≤ 1 / 2) :
    η ^ 2 / 2 ≤ binarySymInfo η ∧ binarySymInfo η ≤ η ^ 2 / 2 + η ^ 4 / 6 := by
  let d' : ℝ → ℝ := fun x ↦ (Real.log (1 + x) - Real.log (1 - x)) / 2
  have hlog1 : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Set.Icc 0 (1 / 2)) :=
    ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hx.1]
  have hlog2 : ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (Set.Icc 0 (1 / 2)) :=
    ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hx.2]
  have hd'_cont : ContinuousOn d' (Set.Icc 0 (1 / 2)) := (hlog1.sub hlog2).div_const 2
  have hd_cont : ContinuousOn binarySymInfo (Set.Icc 0 (1 / 2)) := by
    unfold binarySymInfo
    exact ((by fun_prop : ContinuousOn (fun x : ℝ ↦ (1 + x) / 2) _).mul hlog1).add
      ((by fun_prop : ContinuousOn (fun x : ℝ ↦ (1 - x) / 2) _).mul hlog2)
  have hg₁ : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ d' x - x := fun x hx ↦ by
    have h0 := le_of_hasDerivAt_nonneg_on_Icc (f := fun y ↦ d' y - y)
      (f' := fun y ↦ (1 - y ^ 2)⁻¹ - 1) (hd'_cont.sub continuousOn_id)
      (fun y hy ↦ (hasDerivAt_binarySymInfo_deriv (by linarith [hy.1]) (by linarith [hy.2])).sub
        (hasDerivAt_id y))
      (fun y hy ↦ by
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        linarith [(one_le_inv₀ hpos).2 (by nlinarith [sq_nonneg y] : 1 - y ^ 2 ≤ 1)])
      hx.1 hx.2
    simpa [d'] using h0
  have hf₁ : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), x ^ 2 / 2 ≤ binarySymInfo x := fun x hx ↦ by
    have h0 := le_of_hasDerivAt_nonneg_on_Icc (f := fun y ↦ binarySymInfo y - y ^ 2 / 2)
      (f' := fun y ↦ d' y - ((2 : ℝ) * y ^ (2 - 1)) / 2) (hd_cont.sub (by fun_prop))
      (fun y hy ↦ (hasDerivAt_binarySymInfo (by linarith [hy.1]) (by linarith [hy.2])).sub
        ((hasDerivAt_pow 2 y).div_const 2))
      (fun y hy ↦ by
        linarith [hg₁ y ⟨hy.1.le, hy.2.le⟩, show ((2 : ℝ) * y ^ (2 - 1)) / 2 = y by ring])
      hx.1 hx.2
    simpa using h0
  have hg₂ : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ x + 2 / 3 * x ^ 3 - d' x := fun x hx ↦ by
    have h0 := le_of_hasDerivAt_nonneg_on_Icc (f := fun y ↦ y + 2 / 3 * y ^ 3 - d' y)
      (f' := fun y ↦ (1 + 2 / 3 * ((3 : ℝ) * y ^ (3 - 1))) - (1 - y ^ 2)⁻¹)
      ((by fun_prop : ContinuousOn (fun y : ℝ ↦ y + 2 / 3 * y ^ 3) _).sub hd'_cont)
      (fun y hy ↦ ((hasDerivAt_id y).add ((hasDerivAt_pow 3 y).const_mul (2 / 3))).sub
        (hasDerivAt_binarySymInfo_deriv (by linarith [hy.1]) (by linarith [hy.2])))
      (fun y hy ↦ by
        have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        have hy2 : 0 ≤ 1 - 2 * y ^ 2 := by nlinarith [hy.1, hy.2]
        rw [sub_nonneg, inv_le_iff_one_le_mul₀' hpos]
        nlinarith [mul_nonneg (sq_nonneg y) hy2])
      hx.1 hx.2
    simpa [d'] using h0
  have hf₂ : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), binarySymInfo x ≤ x ^ 2 / 2 + x ^ 4 / 6 := fun x hx ↦ by
    have h0 := le_of_hasDerivAt_nonneg_on_Icc
      (f := fun y ↦ y ^ 2 / 2 + y ^ 4 / 6 - binarySymInfo y)
      (f' := fun y ↦ (((2 : ℝ) * y ^ (2 - 1)) / 2 + ((4 : ℝ) * y ^ (4 - 1)) / 6) - d' y)
      ((by fun_prop : ContinuousOn (fun y : ℝ ↦ y ^ 2 / 2 + y ^ 4 / 6) _).sub hd_cont)
      (fun y hy ↦ (((hasDerivAt_pow 2 y).div_const 2).add ((hasDerivAt_pow 4 y).div_const 6)).sub
        (hasDerivAt_binarySymInfo (by linarith [hy.1]) (by linarith [hy.2])))
      (fun y hy ↦ by
        linarith [hg₂ y ⟨hy.1.le, hy.2.le⟩,
          show ((2 : ℝ) * y ^ (2 - 1)) / 2 + ((4 : ℝ) * y ^ (4 - 1)) / 6 =
            y + 2 / 3 * y ^ 3 by ring])
      hx.1 hx.2
    simp only [binarySymInfo_zero] at h0; linarith
  rcases le_or_gt 0 η with hη0 | hη0
  · exact ⟨hf₁ η ⟨hη0, h₂⟩, hf₂ η ⟨hη0, h₂⟩⟩
  · have hb1 := hf₁ (-η) ⟨by linarith, by linarith⟩
    have hb2 := hf₂ (-η) ⟨by linarith, by linarith⟩
    rw [binarySymInfo_neg, neg_sq] at hb1 hb2
    rw [show (-η) ^ 4 = η ^ 4 by ring] at hb2
    exact ⟨hb1, hb2⟩

/-- Quadratic asymptotic near $0$:
$\lim_{\eta \to 0, \eta \ne 0} d(\eta) / (\eta^2 / 2) = 1$. -/
theorem tendsto_binarySymInfo_div_sq :
    Tendsto (fun η : ℝ ↦ binarySymInfo η / (η ^ 2 / 2)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
  have h_upper : Tendsto (fun η : ℝ ↦ 1 + η ^ 2 / 3) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have hcont : Continuous (fun η : ℝ ↦ 1 + η ^ 2 / 3) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Icc_mem_nhds
      (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))] with η hη_ne hη_Icc
    exact (one_le_div (div_pos (sq_pos_of_ne_zero hη_ne) two_pos)).2
      (binarySymInfo_sub_half_sq_bounds hη_Icc.1 hη_Icc.2).1
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Icc_mem_nhds
      (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))] with η hη_ne hη_Icc
    rw [div_le_iff₀ (div_pos (sq_pos_of_ne_zero hη_ne) two_pos)]
    exact (binarySymInfo_sub_half_sq_bounds hη_Icc.1 hη_Icc.2).2.trans_eq (by ring)

/-- Square-root asymptotic as $q \to 0^+$:
$\lim_{q \to 0^+} \sqrt{d(q) / 2} / (q / 2) = 1$. -/
theorem tendsto_sqrt_binarySymInfo_div_two :
    Tendsto (fun q : ℝ ↦ Real.sqrt (binarySymInfo q / 2) / (q / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 {(0 : ℝ)}ᶜ :=
    nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx
  have hsq : Tendsto ((fun x ↦ Real.sqrt x) ∘ fun q : ℝ ↦ binarySymInfo q / (q ^ 2 / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa only [Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp (tendsto_binarySymInfo_div_sq.mono_left hsub)
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
  dsimp only [Function.comp_apply]
  have hq_ne : q ≠ 0 := hq.ne'
  rw [← Real.sqrt_sq (by positivity : 0 ≤ q / 2), ← Real.sqrt_div' _ (sq_nonneg _)]
  congr 1; field_simp

end BinarySymInfo

section NoisyMajorityModel

/-- Rademacher sign map on `Bool`, mapping `true` to `+1` and `false` to `-1`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of `boolSign`. -/
theorem boolSign_def (b : Bool) : boolSign b = if b then 1 else -1 := by unfold boolSign; rfl

/-- `boolSign true = 1`. -/
@[simp, grind =] theorem boolSign_true : boolSign true = 1 := by simp [boolSign_def]

/-- `boolSign false = -1`. -/
@[simp, grind =] theorem boolSign_false : boolSign false = -1 := by simp [boolSign_def]

/-- Negating a boolean negates its Rademacher sign. -/
@[simp, grind =] theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign_def]

/-- The square of `boolSign b` is `1`. -/
@[simp, grind =] theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign_def]

/-- The absolute value of `boolSign b` is `1`. -/
@[simp, grind =] theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign_def]

/-- Empirical Rademacher sum $S_n(y^n) = \sum_{i=1}^n \mathrm{boolSign}(y_i)$. -/
def majoritySum {n : ℕ} (y : Fin n → Bool) : ℝ := ∑ i : Fin n, boolSign (y i)

/-- Definitional unfolding of `majoritySum`. -/
theorem majoritySum_def {n : ℕ} (y : Fin n → Bool) :
    majoritySum y = ∑ i : Fin n, boolSign (y i) := by unfold majoritySum; rfl

/-- Majority-vote bit $T_n(y^n) = \mathbf{1}\{S_n(y^n) \ge 0\}$. -/
def majorityBit {n : ℕ} (y : Fin n → Bool) : Bool := decide (0 ≤ majoritySum y)

/-- Definitional unfolding of `majorityBit`. -/
theorem majorityBit_def {n : ℕ} (y : Fin n → Bool) :
    majorityBit y = decide (0 ≤ majoritySum y) := by unfold majorityBit; rfl

/-- Negating every coordinate of $y^n$ negates `majoritySum y`. -/
@[simp] theorem majoritySum_not {n : ℕ} (y : Fin n → Bool) :
    majoritySum (fun i ↦ !y i) = -majoritySum y := by
  simp [majoritySum_def, Finset.sum_neg_distrib]

/-- For odd $n$, `majoritySum y` is never zero. -/
theorem majoritySum_ne_zero_of_odd {n : ℕ} (hn : Odd n) (y : Fin n → Bool) :
    majoritySum y ≠ 0 := by
  have hpoint : ∀ i : Fin n, boolSign (y i) = 2 * ((if y i then 1 else 0 : ℕ) : ℝ) - 1 :=
    fun i ↦ by cases y i <;> norm_num
  have hsum : majoritySum y =
      2 * ((∑ i : Fin n, if y i then (1 : ℕ) else 0 : ℕ) : ℝ) - (n : ℝ) := by
    rw [majoritySum_def]
    simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sum]
  intro h0; rw [hsum, sub_eq_zero] at h0
  have hnat : 2 * (∑ i : Fin n, if y i then (1 : ℕ) else 0) = n := by exact_mod_cast h0
  obtain ⟨m, rfl⟩ := hn; omega

/-- For odd $n$, negating every coordinate of $y^n$ flips `majorityBit y`. -/
@[simp] theorem majorityBit_not_of_odd {n : ℕ} (hn : Odd n) (y : Fin n → Bool) :
    majorityBit (fun i ↦ !y i) = !majorityBit y := by
  have hne := majoritySum_ne_zero_of_odd hn y
  rw [majorityBit_def, majorityBit_def, majoritySum_not]
  by_cases h : 0 ≤ majoritySum y
  · have hpos : 0 < majoritySum y := lt_of_le_of_ne h hne.symm
    have hnot : ¬ (0 ≤ -majoritySum y) := by linarith
    simp [h, hnot]
  · have hneg : 0 ≤ -majoritySum y := by linarith
    simp [h, hneg]

/-- Product of `boolSign (majorityBit y)` with `majoritySum y` equals `|majoritySum y|`. -/
@[simp, grind =] theorem boolSign_majorityBit_mul_majoritySum {n : ℕ} (y : Fin n → Bool) :
    boolSign (majorityBit y) * majoritySum y = |majoritySum y| := by
  rw [majorityBit_def, boolSign_def]
  by_cases h : 0 ≤ majoritySum y
  · simp [h, abs_of_nonneg h]
  · push Not at h; simp [not_le.2 h, abs_of_neg h]

/-- Binary 0-1 mismatch loss $\ell(w, y) = \mathbf{1}\{w \ne y\}$ on `Bool`. -/
def zeroOneLoss (w y : Bool) : ℝ := if w != y then 1 else 0

/-- Definitional unfolding of `zeroOneLoss`. -/
theorem zeroOneLoss_def (w y : Bool) : zeroOneLoss w y = if w != y then 1 else 0 := by
  unfold zeroOneLoss; rfl

/-- Rademacher sign formula: $\ell(w, y) = (1 - \mathrm{boolSign}(w) \mathrm{boolSign}(y)) / 2$. -/
theorem zeroOneLoss_eq_sign (w y : Bool) :
    zeroOneLoss w y = (1 - boolSign w * boolSign y) / 2 := by
  cases w <;> cases y <;> norm_num [zeroOneLoss_def, boolSign_def]

/-- Under any probability measure $P_Y$ on `Bool`, `zeroOneLoss` is $(1/4)$-sub-Gaussian. -/
theorem isSubgaussianLoss_zeroOneLoss (P_Y : Measure Bool) [IsProbabilityMeasure P_Y] :
    IsSubgaussianLoss P_Y zeroOneLoss (1 / 4) := by
  have hparam : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by
    ext; rw [coe_subgaussianParam_Icc]; norm_num
  rw [← hparam]
  refine isSubgaussianLoss_of_mem_Icc P_Y (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (fun w ↦ ae_of_all _ fun y ↦ ?_)
  cases w <;> cases y <;> simp [zeroOneLoss_def]

private lemma uniformBoolMeasure_real_singleton (b : Bool) :
    uniformBoolMeasure.real {b} = 1 / 2 := by
  rw [Measure.real, uniformBoolMeasure_singleton]; norm_num

private lemma shannonEntropyReal_uniformBoolMeasure :
    shannonEntropyReal uniformBoolMeasure = Real.log 2 := by
  rw [shannonEntropyReal_def, Fintype.sum_bool, uniformBoolMeasure_real_singleton,
    uniformBoolMeasure_real_singleton, Real.negMulLog, one_div, Real.log_inv]
  ring

/-- Under `uniformBoolMeasure`, every $w \in \mathrm{Bool}$ has population risk $1/2$ for
`zeroOneLoss`. -/
@[simp, grind =] theorem populationRisk_zeroOneLoss_uniformBoolMeasure (w : Bool) :
    populationRisk uniformBoolMeasure zeroOneLoss w = 1 / 2 := by
  rw [populationRisk_def, integral_fintype Integrable.of_finite]
  cases w <;> simp [zeroOneLoss_def, uniformBoolMeasure_real_singleton]

/-- For $n > 0$, $L_n(w) = \frac{1}{2} - \frac{\mathrm{boolSign}(w) S_n(y^n)}{2n}$. -/
theorem empiricalRisk_zeroOneLoss_eq {n : ℕ} (hn : 0 < n) (w : Bool) (y : Fin n → Bool) :
    empiricalRisk zeroOneLoss w y = 1 / 2 - boolSign w * majoritySum y / (2 * (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : (∑ i : Fin n, zeroOneLoss w (y i)) = ((n : ℝ) - boolSign w * majoritySum y) / 2 := by
    simp_rw [zeroOneLoss_eq_sign, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      ← majoritySum_def]
  rw [empiricalRisk_def, hsum]; field_simp

/-- For $n > 0$, $\mathrm{gen}(w, y^n) = \frac{\mathrm{boolSign}(w) S_n(y^n)}{2n}$. -/
theorem genError_zeroOneLoss_eq {n : ℕ} (hn : 0 < n) (w : Bool) (y : Fin n → Bool) :
    genError uniformBoolMeasure zeroOneLoss w y = boolSign w * majoritySum y / (2 * (n : ℝ)) := by
  rw [genError_def, populationRisk_zeroOneLoss_uniformBoolMeasure,
    empiricalRisk_zeroOneLoss_eq hn]; ring

/-- Noisy-majority learner on `Ω × Bool`: given a sample $Y^n(\omega)$ and a BSC match coin
$b \sim \mathrm{Bernoulli}((1 + \eta) / 2)$, outputs $T_n(Y^n(\omega))$ when
$b = \mathrm{true}$ and $!T_n(Y^n(\omega))$ when $b = \mathrm{false}$. -/
def noisyMajority {Ω : Type*} {n : ℕ} (Y_seq : Fin n → Ω → Bool) (ωb : Ω × Bool) : Bool :=
  if ωb.2 then majorityBit (fun i ↦ Y_seq i ωb.1) else !majorityBit (fun i ↦ Y_seq i ωb.1)

/-- Definitional unfolding of `noisyMajority`. -/
theorem noisyMajority_def {Ω : Type*} {n : ℕ} (Y_seq : Fin n → Ω → Bool) (ωb : Ω × Bool) :
    noisyMajority Y_seq ωb =
      if ωb.2 then majorityBit (fun i ↦ Y_seq i ωb.1) else !majorityBit (fun i ↦ Y_seq i ωb.1) := by
  unfold noisyMajority; rfl

/-- Rademacher sign of `noisyMajority`:
$\mathrm{boolSign}(W(\omega, b)) = \mathrm{boolSign}(b) \cdot \mathrm{boolSign}(T_n(Y^n(\omega)))$.
-/
@[simp, grind =] theorem boolSign_noisyMajority {Ω : Type*} {n : ℕ} (Y_seq : Fin n → Ω → Bool)
    (ωb : Ω × Bool) :
    boolSign (noisyMajority Y_seq ωb) =
      boolSign ωb.2 * boolSign (majorityBit (fun i ↦ Y_seq i ωb.1)) := by
  rcases ωb with ⟨ω, b⟩; cases b <;> simp [noisyMajority_def]

end NoisyMajorityModel

section FiniteNIdentities

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma aemeasurable_noisyMajority {n : ℕ} {Y_seq : Fin n → Ω → Bool} {P : Measure Ω}
    {ν : Measure Bool} (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P) :
    AEMeasurable (noisyMajority Y_seq) (P.prod ν) := by
  let φ : (Fin n → Bool) × Bool → Bool :=
    fun yb ↦ if yb.2 then majorityBit yb.1 else !majorityBit yb.1
  exact (Measurable.of_discrete (f := φ)).comp_aemeasurable
    (((AEMeasurable.of_eval hY_meas).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable)

private lemma eq_uniformBoolMeasure_of_measure_true_eq_false (μ : Measure Bool)
    [IsProbabilityMeasure μ] (htf : μ {true} = μ {false}) : μ = uniformBoolMeasure := by
  have huniv : μ {true} + μ {false} = 1 := by
    rw [← measure_union (by simp) (measurableSet_singleton false),
      show ({true} ∪ {false} : Set Bool) = Set.univ by ext b; cases b <;> simp, measure_univ]
  have h2 : (2 : ℝ≥0∞) * μ {false} = 1 := by rw [two_mul, ← huniv, htf]
  have hfalse : μ {false} = (2 : ℝ≥0∞)⁻¹ := by
    rw [← mul_one (2 : ℝ≥0∞)⁻¹, ← h2, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [← μ.toPMF_toMeasure, ← uniformBoolMeasure.toPMF_toMeasure, PMF.toMeasure_inj]
  ext b; cases b <;> simp [Measure.toPMF_apply, htf, hfalse]

private lemma eq_uniformBoolMeasure_of_map_not_eq (μ : Measure Bool) [IsProbabilityMeasure μ]
    (h : μ.map Bool.not = μ) : μ = uniformBoolMeasure := by
  refine eq_uniformBoolMeasure_of_measure_true_eq_false μ ?_
  conv_lhs => rw [← h]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
  congr 1; ext b; cases b <;> simp

private lemma map_fst_prod_eq {β Z : Type*} [MeasurableSpace β] [MeasurableSpace Z]
    {Z_rv : Ω → Z} {P : Measure Ω} (ν : Measure β) [IsProbabilityMeasure ν]
    (hZ : AEMeasurable Z_rv P) :
    (P.prod ν).map (fun ωb : Ω × β ↦ Z_rv ωb.1) = P.map Z_rv := by
  have hfst : (P.prod ν).map Prod.fst = P := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hZ' : AEMeasurable Z_rv ((P.prod ν).map Prod.fst) := by rwa [hfst]
  rw [show (fun ωb : Ω × β ↦ Z_rv ωb.1) = Z_rv ∘ Prod.fst from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hZ' measurable_fst.aemeasurable, hfst]

private lemma mul_log_div_mul_right_rt (a b : ℝ) :
    a * b * Real.log (b / (a * b)) = b * Real.negMulLog a := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [show b / (a * b) = (b * 1) / (b * a) by ring, mul_div_mul_left 1 a hb, one_div,
      Real.log_inv, Real.negMulLog]; ring

/-- For odd $n$ and $Y^n \sim \mathrm{uniformBoolMeasure}^{\otimes n}$, `majorityBit` is uniform on
`Bool`. -/
theorem map_majorityBit_eq_uniformBoolMeasure {n : ℕ} (hn : Odd n) {Y_seq : Fin n → Ω → Bool}
    {P : Measure Ω} [IsProbabilityMeasure P] (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hY : IsIIDSample Y_seq P uniformBoolMeasure) :
    P.map (fun ω ↦ majorityBit (fun i ↦ Y_seq i ω)) = uniformBoolMeasure := by
  have hnot_unif : uniformBoolMeasure.map Bool.not = uniformBoolMeasure := by
    refine eq_uniformBoolMeasure_of_measure_true_eq_false (uniformBoolMeasure.map Bool.not) ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton true),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton false),
      show Bool.not ⁻¹' {true} = {false} by ext b; cases b <;> simp,
      show Bool.not ⁻¹' {false} = {true} by ext b; cases b <;> simp,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  have hnot_iid : IsIIDSample (fun i ω ↦ !Y_seq i ω) P uniformBoolMeasure := by
    rw [← hnot_unif]; exact hY.comp hY_meas (Measurable.of_discrete : Measurable Bool.not)
  have hnot_meas : ∀ i : Fin n, AEMeasurable (fun ω ↦ !Y_seq i ω) P :=
    fun i ↦ (Measurable.of_discrete : Measurable Bool.not).comp_aemeasurable (hY_meas i)
  have hblock_eq : P.map (fun ω i ↦ !Y_seq i ω) = P.map (fun ω i ↦ Y_seq i ω) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hnot_meas).1 hnot_iid.iIndepFun,
      (iIndepFun_iff_map_fun_eq_pi_map hY_meas).1 hY.iIndepFun]
    congr 1; funext i; rw [hnot_iid.map_eq i, hY.map_eq i]
  have hT_meas : AEMeasurable (fun ω ↦ majorityBit (fun i ↦ Y_seq i ω)) P :=
    (Measurable.of_discrete (f := majorityBit)).comp_aemeasurable (AEMeasurable.of_eval hY_meas)
  refine eq_uniformBoolMeasure_of_map_not_eq _ ?_
  rw [AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable hT_meas,
    show (Bool.not ∘ fun ω ↦ majorityBit (fun i ↦ Y_seq i ω)) =
      majorityBit ∘ fun ω i ↦ !Y_seq i ω by
      funext ω; exact (majorityBit_not_of_odd hn (fun i ↦ Y_seq i ω)).symm,
    ← AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable
      (AEMeasurable.of_eval hnot_meas),
    hblock_eq,
    AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable
      (AEMeasurable.of_eval hY_meas)]
  rfl

/-- Integral of `boolSign` against `ProbabilityTheory.bernoulliMeasure true false` with
weight `(1 + η) / 2` equals `η` for `η ∈ [-1, 1]`. -/
theorem integral_boolSign_bernoulliMeasure {η : ℝ} (h₁ : -1 ≤ η) (h₂ : η ≤ 1) :
    ∫ b : Bool, boolSign b
        ∂(ProbabilityTheory.bernoulliMeasure true false ⟨(1 + η) / 2, by linarith, by linarith⟩) =
      η := by
  rw [integral_bernoulliMeasure]
  simp only [boolSign_true, boolSign_false, smul_eq_mul]
  ring

/-- Fubini factorization for expectations involving `boolSign (noisyMajority Y_seq ωb)`:
$\mathbb{E}_Q[\mathrm{boolSign}(W) \Phi] = \eta \mathbb{E}_P[\mathrm{boolSign}(T_n) \Phi]$. -/
theorem integral_boolSign_noisyMajority_mul {n : ℕ} {Y_seq : Fin n → Ω → Bool} {P : Measure Ω}
    [IsProbabilityMeasure P] {η : ℝ} (h₁ : -1 ≤ η) (h₂ : η ≤ 1)
    (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P) {Φ : Ω → ℝ} (hΦ : Integrable Φ P) :
    ∫ ωb, boolSign (noisyMajority Y_seq ωb) * Φ ωb.1
        ∂(P.prod (ProbabilityTheory.bernoulliMeasure true false
          ⟨(1 + η) / 2, by linarith, by linarith⟩)) =
      η * ∫ ω, boolSign (majorityBit (fun i ↦ Y_seq i ω)) * Φ ω ∂P := by
  have hT_meas : AEMeasurable (fun ω ↦ boolSign (majorityBit (fun i ↦ Y_seq i ω))) P :=
    (Measurable.of_discrete (f := fun y ↦ boolSign (majorityBit y))).comp_aemeasurable
      (AEMeasurable.of_eval hY_meas)
  have hTΦ : Integrable (fun ω ↦ boolSign (majorityBit (fun i ↦ Y_seq i ω)) * Φ ω) P :=
    hΦ.bdd_mul hT_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_boolSign])
  have hprod : Integrable (fun ωb : Ω × Bool ↦
      (boolSign (majorityBit (fun i ↦ Y_seq i ωb.1)) * Φ ωb.1) * boolSign ωb.2)
      (P.prod (ProbabilityTheory.bernoulliMeasure true false
        ⟨(1 + η) / 2, by linarith, by linarith⟩)) := hTΦ.mul_prod Integrable.of_finite
  have hcongr : (fun ωb : Ω × Bool ↦ boolSign (noisyMajority Y_seq ωb) * Φ ωb.1) =
      fun ωb : Ω × Bool ↦
        (boolSign (majorityBit (fun i ↦ Y_seq i ωb.1)) * Φ ωb.1) * boolSign ωb.2 := by
    funext ωb; rw [boolSign_noisyMajority]; ring
  rw [hcongr, integral_prod _ hprod]
  simp_rw [integral_const_mul, integral_boolSign_bernoulliMeasure h₁ h₂, integral_mul_const,
    mul_comm]

/-- For odd $n$ and $Y^n \sim \mathrm{uniformBoolMeasure}^{\otimes n}$, `noisyMajority` is uniform.
-/
theorem map_noisyMajority_eq_uniformBoolMeasure {n : ℕ} (hn : Odd n) {Y_seq : Fin n → Ω → Bool}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} (h₁ : -1 ≤ η) (h₂ : η ≤ 1)
    (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hY : IsIIDSample Y_seq P uniformBoolMeasure) :
    (P.prod (ProbabilityTheory.bernoulliMeasure true false
      ⟨(1 + η) / 2, by linarith, by linarith⟩)).map (noisyMajority Y_seq) =
      uniformBoolMeasure := by
  set Q := P.prod (ProbabilityTheory.bernoulliMeasure true false
    ⟨(1 + η) / 2, by linarith, by linarith⟩)
  have hW_meas : AEMeasurable (noisyMajority Y_seq) Q := aemeasurable_noisyMajority hY_meas
  have hT_unif := map_majorityBit_eq_uniformBoolMeasure hn hY_meas hY
  have hT_meas : AEMeasurable (fun ω ↦ majorityBit (fun i ↦ Y_seq i ω)) P :=
    (Measurable.of_discrete (f := majorityBit)).comp_aemeasurable (AEMeasurable.of_eval hY_meas)
  have hmean_T : ∫ ω, boolSign (majorityBit (fun i ↦ Y_seq i ω)) ∂P = 0 := by
    have h := integral_map hT_meas (Measurable.of_discrete (f := boolSign)).aestronglyMeasurable
    rw [hT_unif, integral_fintype Integrable.of_finite, Fintype.sum_bool,
      uniformBoolMeasure_real_singleton, uniformBoolMeasure_real_singleton,
      boolSign_true, boolSign_false] at h
    simpa using h.symm
  have hmean_W : ∫ ωb, boolSign (noisyMajority Y_seq ωb) ∂Q = 0 := by
    simpa only [mul_one, hmean_T, mul_zero] using
      integral_boolSign_noisyMajority_mul h₁ h₂ hY_meas (integrable_const (1 : ℝ))
  set μ := Q.map (noisyMajority Y_seq)
  have hμ_int : μ.real {true} - μ.real {false} = 0 := by
    have h := integral_map hW_meas (Measurable.of_discrete (f := boolSign)).aestronglyMeasurable
    rw [hmean_W, integral_fintype Integrable.of_finite, Fintype.sum_bool, boolSign_true,
      boolSign_false, smul_eq_mul, smul_eq_mul] at h
    linarith
  refine eq_uniformBoolMeasure_of_measure_true_eq_false μ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _),
    ← Measure.real, ← Measure.real]
  linarith

/-- Joint law and mutual information of any two uniformly distributed `Bool` random variables
$A, B$ in terms of their Rademacher correlation $q = \mathbb{E}[\mathrm{boolSign}(A)
\mathrm{boolSign}(B)]$: $q \in [-1, 1]$ and $I(A; B) = d(q)$. -/
theorem toReal_mutualInfoRV_bool_of_unif_corr {Ω' : Type*} [MeasurableSpace Ω'] {A B : Ω' → Bool}
    {Q : Measure Ω'} [IsProbabilityMeasure Q] (hA : AEMeasurable A Q) (hB : AEMeasurable B Q)
    (hA_unif : Q.map A = uniformBoolMeasure) (hB_unif : Q.map B = uniformBoolMeasure) :
    let q := ∫ ω, boolSign (A ω) * boolSign (B ω) ∂Q
    (-1 ≤ q ∧ q ≤ 1) ∧ (mutualInfoRV A B Q).toReal = binarySymInfo q := by
  intro q
  set ρ := Q.map fun ω ↦ (A ω, B ω)
  have hfst : ρ.fst = uniformBoolMeasure := by rw [Measure.fst_map_prodMk₀ hA hB, hA_unif]
  have hsnd : ρ.snd = uniformBoolMeasure := by rw [Measure.snd_map_prodMk₀ hA hB, hB_unif]
  have hfst_sum : ∀ a : Bool, ρ.real {(a, true)} + ρ.real {(a, false)} = 1 / 2 := fun a ↦ by
    have h : ρ.fst.real {a} = ∑ b : Bool, ρ.real {(a, b)} := by
      rw [Measure.real, Measure.fst_apply (measurableSet_singleton a),
        show Prod.fst ⁻¹' ({a} : Set Bool) =
          (({a} : Finset Bool) ×ˢ Finset.univ : Finset (Bool × Bool)) by
          ext ⟨a', b'⟩; cases b' <;> simp [eq_comm],
        ← sum_measure_singleton, Finset.sum_product, Finset.sum_singleton,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]; rfl
    rw [hfst, uniformBoolMeasure_real_singleton, Fintype.sum_bool] at h; exact h.symm
  have hsnd_sum : ∀ b : Bool, ρ.real {(true, b)} + ρ.real {(false, b)} = 1 / 2 := fun b ↦ by
    have h : ρ.snd.real {b} = ∑ a : Bool, ρ.real {(a, b)} := by
      rw [Measure.real, Measure.snd_apply (measurableSet_singleton b),
        show Prod.snd ⁻¹' ({b} : Set Bool) =
          (Finset.univ ×ˢ ({b} : Finset Bool) : Finset (Bool × Bool)) by
          ext ⟨a', b'⟩; cases a' <;> simp [eq_comm],
        ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]; rfl
    rw [hsnd, uniformBoolMeasure_real_singleton, Fintype.sum_bool] at h; exact h.symm
  have hq_eq : q = ρ.real {(true, true)} - ρ.real {(true, false)} - ρ.real {(false, true)} +
      ρ.real {(false, false)} := by
    have h := integral_map (hA.prodMk hB) (Measurable.of_discrete (f := fun z : Bool × Bool ↦
      boolSign z.1 * boolSign z.2)).aestronglyMeasurable
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type] at h
    simp only [Fintype.sum_bool, boolSign_true, boolSign_false, smul_eq_mul] at h
    dsimp [q]; linarith
  have hr1 := hfst_sum true; have hr2 := hfst_sum false
  have hc1 := hsnd_sum true; have hc2 := hsnd_sum false
  have htt : ρ.real {(true, true)} = (1 + q) / 4 := by linarith
  have htf : ρ.real {(true, false)} = (1 - q) / 4 := by linarith
  have hft : ρ.real {(false, true)} = (1 - q) / 4 := by linarith
  have hff : ρ.real {(false, false)} = (1 + q) / 4 := by linarith
  have hq_lo : -1 ≤ q := by linarith [measureReal_nonneg (μ := ρ) (s := {(true, true)})]
  have hq_hi : q ≤ 1 := by linarith [measureReal_nonneg (μ := ρ) (s := {(true, false)})]
  refine ⟨⟨hq_lo, hq_hi⟩, ?_⟩
  rw [mutualInfoRV_def, toReal_mutualInfo_eq, hfst, hsnd, shannonEntropyReal_uniformBoolMeasure]
  change Real.log 2 + Real.log 2 - shannonEntropyReal ρ = binarySymInfo q
  rw [shannonEntropyReal_def, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, htt, htf, hft, hff]
  have hbin : 2 * Real.negMulLog ((1 + q) / 4) + 2 * Real.negMulLog ((1 - q) / 4) =
      Real.log 2 + Real.binEntropy ((1 - q) / 2) := by
    rw [show (1 + q) / 4 = (1 + q) / 2 * (2 : ℝ)⁻¹ by ring,
      show (1 - q) / 4 = (1 - q) / 2 * (2 : ℝ)⁻¹ by ring, Real.negMulLog_mul, Real.negMulLog_mul,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 1 - (1 - q) / 2 = (1 + q) / 2 by ring, Real.negMulLog, Real.negMulLog, Real.negMulLog,
      Real.log_inv]; ring
  rw [binarySymInfo_eq_log_two_sub_binEntropy hq_lo hq_hi]; linarith

/-- Conditional entropy of `noisyMajority Y_seq` given any `Z_rv` through which `majorityBit Y^n`
factors ($T_n = g \circ Z_{\mathrm{rv}}$) equals $\mathrm{Real.binEntropy}((1 - \eta) / 2)$. -/
theorem condEntropyRVReal_noisyMajority_of_factor {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {n : ℕ} {Y_seq : Fin n → Ω → Bool} {Z_rv : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] {η : ℝ} (h₁ : -1 ≤ η) (h₂ : η ≤ 1) (hZ : AEMeasurable Z_rv P)
    (g : Z → Bool) (hfactor : (fun ω ↦ majorityBit (fun i ↦ Y_seq i ω)) = g ∘ Z_rv) :
    condEntropyRVReal (noisyMajority Y_seq) (fun ωb ↦ Z_rv ωb.1)
      (P.prod (ProbabilityTheory.bernoulliMeasure true false
        ⟨(1 + η) / 2, by linarith, by linarith⟩)) = Real.binEntropy ((1 - η) / 2) := by
  set p : Set.Icc (0 : ℝ) 1 := ⟨(1 + η) / 2, by linarith, by linarith⟩
  set Q := P.prod (ProbabilityTheory.bernoulliMeasure true false p)
  have hZ1 : AEMeasurable (fun ωb : Ω × Bool ↦ Z_rv ωb.1) Q :=
    hZ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hW : AEMeasurable (noisyMajority Y_seq) Q := by
    have hW_eq : noisyMajority Y_seq =
        fun ωb : Ω × Bool ↦ if ωb.2 then g (Z_rv ωb.1) else !g (Z_rv ωb.1) := by
      funext ωb; simp [noisyMajority_def, congrFun hfactor ωb.1]
    rw [hW_eq]
    let φ : Z × Bool → Bool := fun zb ↦ if zb.2 then g zb.1 else !g zb.1
    exact (Measurable.of_discrete (f := φ)).comp_aemeasurable
      (hZ1.prodMk measurable_snd.aemeasurable)
  set ρ := Q.map fun ωb ↦ (noisyMajority Y_seq ωb, Z_rv ωb.1)
  have hsnd : ∀ z : Z, ρ.snd.real {z} = (P.map Z_rv).real {z} := fun z ↦ by
    rw [Measure.snd_map_prodMk₀ hW hZ1, map_fst_prod_eq _ hZ]
  have hjoint : ∀ (w : Bool) (z : Z), ρ.real {(w, z)} =
      (if w = g z then (1 + η) / 2 else (1 - η) / 2) * (P.map Z_rv).real {z} := fun w z ↦ by
    rw [Measure.real, Measure.map_apply_of_aemeasurable (hW.prodMk hZ1) (measurableSet_singleton _)]
    by_cases hw : w = g z
    · subst hw
      have hpre : (fun ωb : Ω × Bool ↦ (noisyMajority Y_seq ωb, Z_rv ωb.1)) ⁻¹' {(g z, z)} =
          (Z_rv ⁻¹' {z}) ×ˢ ({true} : Set Bool) := by
        ext ⟨ω, b⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, noisyMajority_def,
          congrFun hfactor ω, Function.comp_apply, Set.mem_prod]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, and_false, iff_false, not_and]
          rintro h rfl; exact Bool.not_ne_self (g (Z_rv ω)) h
        · simp +contextual
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hpre, Measure.prod_prod, ENNReal.toReal_mul,
        ← Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton z), ← Measure.real,
        ← Measure.real,
        bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
          (by simp) (by simp),
        mul_comm]
    · have hw' : w = !g z := by revert hw; cases w <;> cases g z <;> decide
      subst hw'
      have hpre : (fun ωb : Ω × Bool ↦ (noisyMajority Y_seq ωb, Z_rv ωb.1)) ⁻¹' {(!g z, z)} =
          (Z_rv ⁻¹' {z}) ×ˢ ({false} : Set Bool) := by
        ext ⟨ω, b⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, noisyMajority_def,
          congrFun hfactor ω, Function.comp_apply, Set.mem_prod]
        cases b
        · simp +contextual
        · simp only [↓reduceIte, reduceCtorEq, and_false, iff_false, not_and]
          rintro h rfl; exact (Bool.not_ne_self (g (Z_rv ω))).symm h
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw), hpre, Measure.prod_prod, ENNReal.toReal_mul,
        ← Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton z), ← Measure.real,
        ← Measure.real,
        bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
          (by simp) (by simp),
        show 1 - (p : ℝ) = (1 - η) / 2 by simp [p]; ring, mul_comm]
  rw [condEntropyRVReal_def]; change condEntropyReal ρ = Real.binEntropy ((1 - η) / 2)
  rw [condEntropyReal_def]
  have hinner : ∀ z : Z, (∑ w : Bool,
      ρ.real {(w, z)} * Real.log (ρ.snd.real {z} / ρ.real {(w, z)})) =
      (P.map Z_rv).real {z} * Real.binEntropy ((1 - η) / 2) := fun z ↦ by
    rw [hsnd z, Fintype.sum_bool, hjoint true z, hjoint false z,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 1 - (1 - η) / 2 = (1 + η) / 2 by ring]
    cases g z <;> simp only [reduceCtorEq, ↓reduceIte, mul_log_div_mul_right_rt] <;> ring
  have hsum_one : ∑ z : Z, (P.map Z_rv).real {z} = 1 := by
    have h : (P.map Z_rv).real Set.univ = ∑ z : Z, (P.map Z_rv).real {z} := by
      rw [show (Set.univ : Set Z) = ↑(Finset.univ : Finset Z) by simp, Measure.real,
        ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
    simpa only [probReal_univ] using h.symm
  simp_rw [hinner, ← Finset.sum_mul, hsum_one, one_mul]

/-- Mutual information identities for the noisy-majority learner: for odd $n$ and i.i.d. uniform
$X^n = Y^n \sim \mathrm{uniformBoolMeasure}^{\otimes n}$,
$I(W; X^n) = I(W; Y^n) = I(W; T_n) = d(\eta)$. -/
theorem prop_gen_tight_mutualInfo_eq {n : ℕ} (hn : Odd n) {Y_seq : Fin n → Ω → Bool}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} (h₁ : -1 ≤ η) (h₂ : η ≤ 1)
    (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hY : IsIIDSample Y_seq P uniformBoolMeasure) :
    let Q := P.prod (ProbabilityTheory.bernoulliMeasure true false
      ⟨(1 + η) / 2, by linarith, by linarith⟩)
    let W := noisyMajority Y_seq
    let Yn := fun ωb : Ω × Bool ↦ fun i : Fin n ↦ Y_seq i ωb.1
    let Tn := fun ωb : Ω × Bool ↦ majorityBit (fun i ↦ Y_seq i ωb.1)
    (mutualInfoRV W Yn Q).toReal = binarySymInfo η ∧
      (mutualInfoRV W Tn Q).toReal = binarySymInfo η := by
  intro Q W Yn Tn
  have hYn_ae : AEMeasurable (fun ω i ↦ Y_seq i ω) P := AEMeasurable.of_eval hY_meas
  have hTn_ae : AEMeasurable (fun ω ↦ majorityBit (fun i ↦ Y_seq i ω)) P :=
    (Measurable.of_discrete (f := majorityBit)).comp_aemeasurable hYn_ae
  have hW_ae : AEMeasurable W Q := aemeasurable_noisyMajority hY_meas
  have hYn1 : AEMeasurable Yn Q :=
    hYn_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hTn1 : AEMeasurable Tn Q :=
    hTn_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hHW : shannonEntropyRVReal W Q = Real.log 2 := by
    rw [shannonEntropyRVReal_def, map_noisyMajority_eq_uniformBoolMeasure hn h₁ h₂ hY_meas hY,
      shannonEntropyReal_uniformBoolMeasure]
  refine ⟨?_, ?_⟩
  · rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hW_ae hYn1, hHW,
      condEntropyRVReal_noisyMajority_of_factor h₁ h₂ hYn_ae majorityBit rfl,
      binarySymInfo_eq_log_two_sub_binEntropy h₁ h₂]
  · rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hW_ae hTn1, hHW,
      condEntropyRVReal_noisyMajority_of_factor h₁ h₂ hTn_ae id rfl,
      binarySymInfo_eq_log_two_sub_binEntropy h₁ h₂]

/-- Exact expected generalization gap of the noisy-majority learner: for $n > 0$ and
$\eta \in [-1, 1]$, $\mathbb{E}[\mathrm{gen}(W, Y^n)] = \frac{\eta}{2n} \mathbb{E}[|S_n(Y^n)|]$. -/
theorem prop_gen_tight_expected_genError_eq {n : ℕ} (hn : 0 < n) {Y_seq : Fin n → Ω → Bool}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} (h₁ : -1 ≤ η) (h₂ : η ≤ 1)
    (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P) :
    ∫ ωb, genError uniformBoolMeasure zeroOneLoss (noisyMajority Y_seq ωb)
        (fun i ↦ Y_seq i ωb.1)
        ∂(P.prod (ProbabilityTheory.bernoulliMeasure true false
          ⟨(1 + η) / 2, by linarith, by linarith⟩)) =
      η / (2 * (n : ℝ)) * ∫ ω, |majoritySum (fun i ↦ Y_seq i ω)| ∂P := by
  have hS_int : Integrable (fun ω ↦ majoritySum (fun i ↦ Y_seq i ω) / (2 * (n : ℝ))) P := by
    have hmap : Integrable (fun y : Fin n → Bool ↦ majoritySum y / (2 * (n : ℝ)))
        (P.map fun ω i ↦ Y_seq i ω) := Integrable.of_finite
    exact (integrable_map_measure hmap.aestronglyMeasurable (AEMeasurable.of_eval hY_meas)).1 hmap
  have hcongr : (fun ωb : Ω × Bool ↦
      genError uniformBoolMeasure zeroOneLoss (noisyMajority Y_seq ωb) (fun i ↦ Y_seq i ωb.1)) =
      fun ωb : Ω × Bool ↦
        boolSign (noisyMajority Y_seq ωb) *
          (majoritySum (fun i ↦ Y_seq i ωb.1) / (2 * (n : ℝ))) := by
    funext ωb; rw [genError_zeroOneLoss_eq hn, mul_div_assoc]
  rw [hcongr, integral_boolSign_noisyMajority_mul h₁ h₂ hY_meas hS_int]
  have hinner : (fun ω ↦ boolSign (majorityBit (fun i ↦ Y_seq i ω)) *
      (majoritySum (fun i ↦ Y_seq i ω) / (2 * (n : ℝ)))) =
      fun ω ↦ (2 * (n : ℝ))⁻¹ * |majoritySum (fun i ↦ Y_seq i ω)| := by
    funext ω; rw [← mul_div_assoc, boolSign_majorityBit_mul_majoritySum, div_eq_inv_mul]
  rw [hinner, integral_const_mul, div_eq_mul_inv, mul_assoc]

/-- For the noisy-majority setting ($X = Y \sim \mathrm{uniformBoolMeasure}$, $\sigma^2 = 1/4$,
$\epsilon_n = d(\eta)$ with $\eta \in [-1, 1]$ and $n > 0$), the right-hand side of the selective
privacy generalization bound equals $\sqrt{\epsilon_n / (2n)} = \sqrt{d(\eta) / (2n)}$. -/
theorem prop_gen_tight_main_bound_rhs {n : ℕ} (hn : 0 < n) {η : ℝ} (h₁ : -1 ≤ η) (h₂ : η ≤ 1) :
    let P_XY : Measure (Bool × Bool) := uniformBoolMeasure.map fun b ↦ (b, b)
    let ε_n : ℝ := binarySymInfo η
    Real.sqrt (2 * ((1 / 4 : ℝ≥0) : ℝ) * min (shannonEntropyReal P_XY.snd)
      (condEntropyReal (P_XY.map Prod.swap) + ε_n / (n : ℝ))) =
      Real.sqrt (ε_n / (2 * (n : ℝ))) := by
  intro P_XY ε_n
  have hsnd : P_XY.snd = uniformBoolMeasure := by
    rw [Measure.snd, Measure.map_map measurable_snd Measurable.of_discrete,
      show (Prod.snd ∘ fun b : Bool ↦ (b, b)) = id from rfl, Measure.map_id]
  have hcond : condEntropyReal (P_XY.map Prod.swap) = 0 := by
    have hswap : P_XY.map Prod.swap = uniformBoolMeasure.map fun b ↦ (b, b) := by
      rw [Measure.map_map measurable_swap Measurable.of_discrete]; rfl
    rw [hswap]; exact condEntropyRVReal_comp_self (g := id) measurable_id measurable_id.aemeasurable
  have hle : ε_n / (n : ℝ) ≤ Real.log 2 :=
    (div_le_self (binarySymInfo_nonneg h₁ h₂) (Nat.one_le_cast.2 hn)).trans
      (binarySymInfo_le_log_two h₁ h₂)
  rw [hsnd, shannonEntropyReal_uniformBoolMeasure, hcond, zero_add, min_eq_right hle]
  congr 1; push_cast; ring

/-- Exchangeability of $\mathbb{E}[\mathrm{boolSign}(T_n) \mathrm{boolSign}(Y_i)]$ across
coordinates $i : \mathrm{Fin}\; n$ for an i.i.d. sample:
$\mathbb{E}[\mathrm{boolSign}(T_n) \mathrm{boolSign}(Y_i)] = \frac{1}{n} \mathbb{E}[|S_n|]$. -/
theorem integral_boolSign_majorityBit_mul_coord {n : ℕ} {Y_seq : Fin n → Ω → Bool} {P : Measure Ω}
    [IsProbabilityMeasure P] {P_Y : Measure Bool} [IsProbabilityMeasure P_Y]
    (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P) (hY : IsIIDSample Y_seq P P_Y)
    (i : Fin n) :
    ∫ ω, boolSign (majorityBit (fun k ↦ Y_seq k ω)) * boolSign (Y_seq i ω) ∂P =
      (n : ℝ)⁻¹ * ∫ ω, |majoritySum (fun k ↦ Y_seq k ω)| ∂P := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  have hYn_ae : AEMeasurable (fun ω k ↦ Y_seq k ω) P := AEMeasurable.of_eval hY_meas
  have hpi : P.map (fun ω k ↦ Y_seq k ω) = Measure.pi (fun _ : Fin n ↦ P_Y) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hY_meas).1 hY.iIndepFun]
    congr 1; funext k; exact hY.map_eq k
  have hswap_eq : ∀ j : Fin n,
      ∫ ω, boolSign (majorityBit (fun k ↦ Y_seq k ω)) * boolSign (Y_seq j ω) ∂P =
        ∫ ω, boolSign (majorityBit (fun k ↦ Y_seq k ω)) * boolSign (Y_seq i ω) ∂P := fun j ↦ by
    let σ : Fin n ≃ Fin n := Equiv.swap i j
    let e : (Fin n → Bool) ≃ᵐ (Fin n → Bool) := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Bool) σ
    have hmap_e : (Measure.pi fun _ : Fin n ↦ P_Y).map e = Measure.pi fun _ : Fin n ↦ P_Y :=
      Measure.pi_map_piCongrLeft σ (fun _ : Fin n ↦ P_Y)
    have he_σ : ∀ (y : Fin n → Bool) (k : Fin n), e y (σ k) = y k :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ Bool) σ
    have he_k : ∀ (y : Fin n → Bool) (k : Fin n), e y k = y (σ.symm k) := fun y k ↦ by
      simpa using he_σ y (σ.symm k)
    have hsum_e : ∀ y : Fin n → Bool, majoritySum (e y) = majoritySum y := fun y ↦ by
      rw [majoritySum_def, majoritySum_def]; simp_rw [he_k]
      exact σ.symm.sum_comp (fun k ↦ boolSign (y k))
    have hbit_e : ∀ y : Fin n → Bool, majorityBit (e y) = majorityBit y := fun y ↦ by
      rw [majorityBit_def, majorityBit_def, hsum_e]
    have he_apply : ∀ y : Fin n → Bool, e y j = y i := fun y ↦ by simpa [σ] using he_σ y i
    let φ : (Fin n → Bool) → ℝ := fun y ↦ boolSign (majorityBit y) * boolSign (y j)
    let ψ : (Fin n → Bool) → ℝ := fun y ↦ boolSign (majorityBit y) * boolSign (y i)
    have hφe : ∀ y : Fin n → Bool, φ (e y) = ψ y := fun y ↦ by simp [φ, ψ, hbit_e, he_apply]
    rw [← integral_map hYn_ae (Measurable.of_discrete (f := φ)).aestronglyMeasurable,
      ← integral_map hYn_ae (Measurable.of_discrete (f := ψ)).aestronglyMeasurable, hpi]
    nth_rw 1 [← hmap_e]
    rw [integral_map e.measurable.aemeasurable
      (Measurable.of_discrete (f := φ)).aestronglyMeasurable]
    simp_rw [hφe]
  have hsum : (∑ j : Fin n,
      ∫ ω, boolSign (majorityBit (fun k ↦ Y_seq k ω)) * boolSign (Y_seq j ω) ∂P) =
      ∫ ω, |majoritySum (fun k ↦ Y_seq k ω)| ∂P := by
    rw [← integral_finsetSum _ fun j _ ↦ by
      have hmap : Integrable (fun y : Fin n → Bool ↦ boolSign (majorityBit y) * boolSign (y j))
          (P.map fun ω k ↦ Y_seq k ω) := Integrable.of_finite
      exact (integrable_map_measure hmap.aestronglyMeasurable hYn_ae).1 hmap]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only; rw [← Finset.mul_sum, ← majoritySum_def, boolSign_majorityBit_mul_majoritySum]
  simp_rw [hswap_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [← hsum, inv_mul_cancel_left₀ hn']

/-- Coordinatewise Rademacher correlation of $W$ with each sample coordinate $Y_i$:
$\mathbb{E}[\mathrm{boolSign}(W) \mathrm{boolSign}(Y_i)] = q_n := \frac{\eta}{n} \mathbb{E}[|S_n|]$.
-/
theorem prop_gen_tight_coord_corr_eq {n : ℕ} {Y_seq : Fin n → Ω → Bool} {P : Measure Ω}
    [IsProbabilityMeasure P] {P_Y : Measure Bool} [IsProbabilityMeasure P_Y] {η : ℝ}
    (h₁ : -1 ≤ η) (h₂ : η ≤ 1) (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hY : IsIIDSample Y_seq P P_Y) (i : Fin n) :
    ∫ ωb, boolSign (noisyMajority Y_seq ωb) * boolSign (Y_seq i ωb.1)
        ∂(P.prod (ProbabilityTheory.bernoulliMeasure true false
          ⟨(1 + η) / 2, by linarith, by linarith⟩)) =
      η / (n : ℝ) * ∫ ω, |majoritySum (fun k ↦ Y_seq k ω)| ∂P := by
  have hYi_int : Integrable (fun ω ↦ boolSign (Y_seq i ω)) P := by
    have hmap : Integrable boolSign (P.map (Y_seq i)) := Integrable.of_finite
    exact (integrable_map_measure hmap.aestronglyMeasurable (hY_meas i)).1 hmap
  rw [integral_boolSign_noisyMajority_mul h₁ h₂ hY_meas hYi_int,
    integral_boolSign_majorityBit_mul_coord hY_meas hY i, div_eq_mul_inv, mul_assoc]

/-- Coordinatewise mutual information of the noisy-majority learner: for odd $n$ and i.i.d. uniform
$X^n = Y^n \sim \mathrm{uniformBoolMeasure}^{\otimes n}$, for every $i : \mathrm{Fin}\; n$,
$I(W; X_i) = I(W; Y_i) = d(q_n)$ where $q_n = \frac{\eta}{n} \mathbb{E}[|S_n|] \in [-1, 1]$. -/
theorem prop_gen_tight_coord_mutualInfo_eq {n : ℕ} (hn : Odd n) {Y_seq : Fin n → Ω → Bool}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} (h₁ : -1 ≤ η) (h₂ : η ≤ 1)
    (hY_meas : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hY : IsIIDSample Y_seq P uniformBoolMeasure) (i : Fin n) :
    let Q := P.prod (ProbabilityTheory.bernoulliMeasure true false
      ⟨(1 + η) / 2, by linarith, by linarith⟩)
    let W := noisyMajority Y_seq
    let Yi := fun ωb : Ω × Bool ↦ Y_seq i ωb.1
    let q_n := η / (n : ℝ) * ∫ ω, |majoritySum (fun k ↦ Y_seq k ω)| ∂P
    (-1 ≤ q_n ∧ q_n ≤ 1) ∧ (mutualInfoRV W Yi Q).toReal = binarySymInfo q_n := by
  intro Q W Yi q_n
  have hW_ae : AEMeasurable W Q := aemeasurable_noisyMajority hY_meas
  have hYi_ae : AEMeasurable Yi Q :=
    (hY_meas i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hW_unif : Q.map W = uniformBoolMeasure :=
    map_noisyMajority_eq_uniformBoolMeasure hn h₁ h₂ hY_meas hY
  have hYi_unif : Q.map Yi = uniformBoolMeasure := by
    rw [map_fst_prod_eq _ (hY_meas i), hY.map_eq i]
  have hcorr := toReal_mutualInfoRV_bool_of_unif_corr hW_ae hYi_ae hW_unif hYi_unif
  dsimp only at hcorr
  rwa [prop_gen_tight_coord_corr_eq h₁ h₂ hY_meas hY i] at hcorr

/-- For the noisy-majority setting ($X = Y \sim \mathrm{uniformBoolMeasure}$, $\sigma^2 = 1/4$,
$I(W; X_i) = d(q_n)$ with $q_n \in [-1, 1]$ and $n > 0$), the right-hand side of the
individual-sample generalization bound equals $\sqrt{d(q_n) / 2}$. -/
theorem prop_gen_tight_individual_bound_rhs {n : ℕ} (hn : 0 < n) {q_n : ℝ} (h₁ : -1 ≤ q_n)
    (h₂ : q_n ≤ 1) :
    let P_XY : Measure (Bool × Bool) := uniformBoolMeasure.map fun b ↦ (b, b)
    (n : ℝ)⁻¹ * ∑ _i : Fin n, Real.sqrt (2 * ((1 / 4 : ℝ≥0) : ℝ) *
      min (shannonEntropyReal P_XY.snd)
        (condEntropyReal (P_XY.map Prod.swap) + binarySymInfo q_n)) =
      Real.sqrt (binarySymInfo q_n / 2) := by
  intro P_XY
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 := prop_gen_tight_main_bound_rhs zero_lt_one h₁ h₂
  dsimp only at h1
  rw [Nat.cast_one, div_one, mul_one] at h1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn', h1]

end FiniteNIdentities

section WallisAsymptotics

private lemma sum_abs_rademacher_binomial (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 2),
        ((2 * m + 1).choose k : ℝ) * |2 * (k : ℝ) - ((2 * m + 1 : ℕ) : ℝ)| =
      2 * ((2 * m + 1 : ℕ) : ℝ) * (m.centralBinom : ℝ) := by
  have hsplit : ∑ k ∈ Finset.range (2 * m + 2),
      ((2 * m + 1).choose k : ℝ) * |2 * (k : ℝ) - ((2 * m + 1 : ℕ) : ℝ)| =
      (∑ k ∈ Finset.range (m + 1),
        ((2 * m + 1).choose k : ℝ) * |2 * (k : ℝ) - ((2 * m + 1 : ℕ) : ℝ)|) +
      (∑ j ∈ Finset.range (m + 1),
        ((2 * m + 1).choose (m + 1 + j) : ℝ) *
          |2 * ((m + 1 + j : ℕ) : ℝ) - ((2 * m + 1 : ℕ) : ℝ)|) := by
    rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
  have hreflect :
      (∑ k ∈ Finset.range (m + 1),
        ((2 * m + 1).choose k : ℝ) * |2 * (k : ℝ) - ((2 * m + 1 : ℕ) : ℝ)|) =
      ∑ j ∈ Finset.range (m + 1),
        ((2 * m + 1).choose (m + 1 + j) : ℝ) * (2 * (j : ℝ) + 1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : m + 1 - 1 - j = m - j := by omega
    rw [hsub, ← Nat.choose_symm (by omega : m - j ≤ 2 * m + 1),
      show 2 * m + 1 - (m - j) = m + 1 + j by omega]
    congr 1
    have hneg : 2 * ((m - j : ℕ) : ℝ) - ((2 * m + 1 : ℕ) : ℝ) = -(2 * (j : ℝ) + 1) := by
      rw [Nat.cast_sub hjm]; push_cast; ring
    rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
  have hupper :
      (∑ j ∈ Finset.range (m + 1),
        ((2 * m + 1).choose (m + 1 + j) : ℝ) *
          |2 * ((m + 1 + j : ℕ) : ℝ) - ((2 * m + 1 : ℕ) : ℝ)|) =
      ∑ j ∈ Finset.range (m + 1),
        ((2 * m + 1).choose (m + 1 + j) : ℝ) * (2 * (j : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hpos : 2 * ((m + 1 + j : ℕ) : ℝ) - ((2 * m + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by
      push_cast; ring
    rw [hpos, abs_of_nonneg (by positivity)]
  have htelescope_term : ∀ j : ℕ,
      ((2 * m + 1).choose (m + 1 + j) : ℝ) * (2 * (j : ℝ) + 1) =
        ((2 * m + 1 : ℕ) : ℝ) *
          (((2 * m).choose (m + j) : ℝ) - ((2 * m).choose (m + (j + 1)) : ℝ)) := fun j ↦ by
    have habs_nat : (2 * m + 1) * (2 * m).choose (m + j) =
        (2 * m + 1).choose (m + j + 1) * (m + j + 1) :=
      Nat.add_one_mul_choose_eq (2 * m) (m + j)
    have hpas_nat : (2 * m + 1).choose (m + j + 1) =
        (2 * m).choose (m + j) + (2 * m).choose (m + j + 1) :=
      Nat.choose_succ_succ (2 * m) (m + j)
    have habs : ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).choose (m + j) : ℝ) =
        ((2 * m + 1).choose (m + j + 1) : ℝ) * ((m + j + 1 : ℕ) : ℝ) := by
      exact_mod_cast habs_nat
    have hpas : ((2 * m + 1).choose (m + j + 1) : ℝ) =
        ((2 * m).choose (m + j) : ℝ) + ((2 * m).choose (m + j + 1) : ℝ) := by
      exact_mod_cast hpas_nat
    rw [show m + 1 + j = m + j + 1 by omega, show m + (j + 1) = m + j + 1 by omega]
    push_cast at habs ⊢
    linear_combination -2 * habs - (2 * (m : ℝ) + 1) * hpas
  have htelescope :
      ∑ j ∈ Finset.range (m + 1),
        ((2 * m + 1).choose (m + 1 + j) : ℝ) * (2 * (j : ℝ) + 1) =
      ((2 * m + 1 : ℕ) : ℝ) * (m.centralBinom : ℝ) := by
    simp_rw [htelescope_term, ← Finset.mul_sum]
    rw [Finset.sum_range_sub' (fun j ↦ ((2 * m).choose (m + j) : ℝ)) (m + 1),
      add_zero, show m + (m + 1) = 2 * m + 1 by omega,
      Nat.choose_eq_zero_of_lt (by omega : 2 * m < 2 * m + 1), Nat.cast_zero, sub_zero,
      Nat.centralBinom_eq_two_mul_choose]
  rw [hsplit, hreflect, hupper, htelescope]; ring

/-- Exact closed-form expected absolute Rademacher sum for odd length $2m + 1$:
for i.i.d. $Y_1, \ldots, Y_{2m+1} \sim \mathrm{uniformBoolMeasure}$,
$\mathbb{E}|S_{2m+1}| = \frac{2m + 1}{4^m} \binom{2m}{m}$. -/
theorem integral_abs_majoritySum_eq_centralBinom {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {Y_seq : Fin (2 * m + 1) → Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY_meas : ∀ i : Fin (2 * m + 1), AEMeasurable (Y_seq i) P)
    (hY : IsIIDSample Y_seq P uniformBoolMeasure) :
    ∫ ω, |majoritySum (fun i ↦ Y_seq i ω)| ∂P =
      ((2 * m + 1 : ℕ) : ℝ) / (4 : ℝ) ^ m * (m.centralBinom : ℝ) := by
  let μ : Measure (Fin (2 * m + 1) → Bool) := Measure.pi fun _ ↦ uniformBoolMeasure
  have hYn_ae : AEMeasurable (fun ω i ↦ Y_seq i ω) P := AEMeasurable.of_eval hY_meas
  have hpi : P.map (fun ω i ↦ Y_seq i ω) = μ := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hY_meas).1 hY.iIndepFun]
    congr 1; funext i; exact hY.map_eq i
  have hint_eq : ∫ ω, |majoritySum (fun i ↦ Y_seq i ω)| ∂P =
      ∫ y, |majoritySum y| ∂μ := by
    rw [← hpi, integral_map hYn_ae
      (Measurable.of_discrete (f := fun y ↦ |majoritySum y|)).aestronglyMeasurable]
  have hμ_sing : ∀ y : Fin (2 * m + 1) → Bool,
      μ.real {y} = ((2 : ℝ) ^ (2 * m + 1))⁻¹ := fun y ↦ by
    have hset : ({y} : Set (Fin (2 * m + 1) → Bool)) = Set.univ.pi fun i ↦ {y i} := by
      ext z; simp [funext_iff]
    rw [Measure.real, hset, Measure.pi_pi]
    simp only [uniformBoolMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow]
  have hmaj_card : ∀ y : Fin (2 * m + 1) → Bool,
      majoritySum y = 2 * ((Finset.univ.filter fun i ↦ y i = true).card : ℝ) -
        ((2 * m + 1 : ℕ) : ℝ) := fun y ↦ by
    have hpt : ∀ i : Fin (2 * m + 1),
        boolSign (y i) = (if y i = true then (2 : ℝ) else 0) - 1 := fun i ↦ by
      cases y i <;> norm_num
    rw [majoritySum_def]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one,
      mul_comm _ (2 : ℝ)]
  let e : (Fin (2 * m + 1) → Bool) ≃ Finset (Fin (2 * m + 1)) :=
    { toFun := fun y ↦ Finset.univ.filter fun i ↦ y i = true
      invFun := fun s i ↦ decide (i ∈ s)
      left_inv := fun y ↦ by funext i; cases h : y i <;> simp [h]
      right_inv := fun s ↦ by ext i; simp }
  have hsum_eq : ∑ y : Fin (2 * m + 1) → Bool, |majoritySum y| =
      ∑ k ∈ Finset.range (2 * m + 2),
        ((2 * m + 1).choose k : ℝ) * |2 * (k : ℝ) - ((2 * m + 1 : ℕ) : ℝ)| := by
    calc ∑ y : Fin (2 * m + 1) → Bool, |majoritySum y|
        = ∑ y : Fin (2 * m + 1) → Bool,
            |2 * ((e y).card : ℝ) - ((2 * m + 1 : ℕ) : ℝ)| :=
          Finset.sum_congr rfl fun y _ ↦ by rw [hmaj_card y]; rfl
      _ = ∑ s : Finset (Fin (2 * m + 1)),
            |2 * (s.card : ℝ) - ((2 * m + 1 : ℕ) : ℝ)| :=
          Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      _ = ∑ k ∈ Finset.range (2 * m + 2),
            ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (2 * m + 1)) ↦ s.card = k),
              |2 * (s.card : ℝ) - ((2 * m + 1 : ℕ) : ℝ)| := by
          rw [Finset.sum_fiberwise_of_maps_to]
          intro s _
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (by
            simpa only [Fintype.card_fin] using s.card_le_univ))
      _ = ∑ k ∈ Finset.range (2 * m + 2),
            ((2 * m + 1).choose k : ℝ) * |2 * (k : ℝ) - ((2 * m + 1 : ℕ) : ℝ)| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hfilt : Finset.univ.filter (fun s : Finset (Fin (2 * m + 1)) ↦ s.card = k) =
              Finset.powersetCard k (Finset.univ : Finset (Fin (2 * m + 1))) := by
            ext s; simp [Finset.mem_powersetCard]
          rw [Finset.sum_congr rfl (fun s hs ↦ by
              rw [(Finset.mem_filter.mp hs).2]), Finset.sum_const, hfilt,
            Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hint_eq, integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, hμ_sing, ← Finset.mul_sum, hsum_eq, sum_abs_rademacher_binomial]
  have hpow : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
    rw [pow_succ', pow_mul]; norm_num
  rw [hpow]
  have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

/-- Wallis asymptotic for the expected absolute Rademacher sum:
$\frac{(2m + 1) \binom{2m}{m} / 4^m}{\sqrt{2(2m + 1) / \pi}} \to 1$ as $m \to \infty$. -/
theorem tendsto_expected_abs_majoritySum_div_sqrt :
    Tendsto (fun m : ℕ ↦
      (((2 * m + 1 : ℕ) : ℝ) / (4 : ℝ) ^ m * (m.centralBinom : ℝ)) /
        Real.sqrt (2 * ((2 * m + 1 : ℕ) : ℝ) / Real.pi))
      atTop (nhds 1) := by
  have hupper_lim : Tendsto (fun m : ℕ ↦ Real.sqrt (1 + 1 / (2 * (m : ℝ)))) atTop (nhds 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / (2 * (m : ℝ))) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    rw [add_zero] at hinv
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · refine Eventually.of_forall fun m ↦ ?_
    have hpi : 0 < Real.pi := Real.pi_pos
    have hodd : 0 < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    have hden_pos : 0 < Real.sqrt (2 * ((2 * m + 1 : ℕ) : ℝ) / Real.pi) :=
      Real.sqrt_pos.2 (by positivity)
    rw [one_le_div hden_pos]
    have hlb := Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom m
    have hcb : ((2 * m + 1 : ℕ) : ℝ) / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) ≤
        ((2 * m + 1 : ℕ) : ℝ) / (4 : ℝ) ^ m * (m.centralBinom : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlb.le
        (by positivity : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) / (4 : ℝ) ^ m)
      have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
      refine le_trans ?_ h1
      rw [show ((2 * m + 1 : ℕ) : ℝ) / (4 : ℝ) ^ m *
          (4 ^ m / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) =
          ((2 * m + 1 : ℕ) : ℝ) / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) by field_simp]
    refine le_trans (le_of_eq ?_) hcb
    have hsq : (Real.sqrt (2 * ((2 * m + 1 : ℕ) : ℝ) / Real.pi)) ^ 2 =
        (((2 * m + 1 : ℕ) : ℝ) / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by positivity)]
      have hhalf : (m : ℝ) + 1 / 2 = ((2 * m + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
      rw [hhalf]; field_simp
    exact (sq_eq_sq₀ hden_pos.le (by positivity)).mp hsq
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hodd : 0 < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    have hden_pos : 0 < Real.sqrt (2 * ((2 * m + 1 : ℕ) : ℝ) / Real.pi) :=
      Real.sqrt_pos.2 (by positivity)
    have hub := Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul hm
    have hcb : ((2 * m + 1 : ℕ) : ℝ) / (4 : ℝ) ^ m * (m.centralBinom : ℝ) ≤
        ((2 * m + 1 : ℕ) : ℝ) / Real.sqrt (Real.pi * m) := by
      have h1 := mul_le_mul_of_nonneg_left hub.le
        (by positivity : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) / (4 : ℝ) ^ m)
      have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
      refine h1.trans (le_of_eq ?_)
      field_simp
    have hdiv := div_le_div_of_nonneg_right hcb hden_pos.le
    refine hdiv.trans (le_of_eq ?_)
    have hsq : (((2 * m + 1 : ℕ) : ℝ) / Real.sqrt (Real.pi * m) /
          Real.sqrt (2 * ((2 * m + 1 : ℕ) : ℝ) / Real.pi)) ^ 2 =
        (Real.sqrt (1 + 1 / (2 * (m : ℝ)))) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      push_cast; field_simp
    exact (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq

/-- Proposition 3 (`\eqref{eq:rate-tight}`): for any odd-length i.i.d. uniform binary sample family
and any sequence $\eta_m \downarrow 0$, the expected generalization gap of the noisy-majority
learner satisfies
$\mathbb{E}[\mathrm{gen}(W, Y^{2m+1})] / \sqrt{d(\eta_m) / (\pi (2m + 1))} \to 1$. -/
theorem prop_gen_tight_tendsto_div_sqrt_pi {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Y_seq : ∀ m, Fin (2 * m + 1) → Ω m → Bool}
    (hY_meas : ∀ m i, AEMeasurable (Y_seq m i) (P m))
    (hY : ∀ m, IsIIDSample (Y_seq m) (P m) uniformBoolMeasure)
    {η : ℕ → ℝ} (hη_pos : ∀ᶠ m in atTop, 0 < η m) (hη_lim : Tendsto η atTop (nhds 0)) :
    Tendsto (fun m ↦
      (∫ ωb, genError uniformBoolMeasure zeroOneLoss (noisyMajority (Y_seq m) ωb)
          (fun i ↦ Y_seq m i ωb.1)
          ∂((P m).prod (ProbabilityTheory.bernoulliMeasure true false
            (Set.projIcc 0 1 zero_le_one ((1 + η m) / 2))))) /
        Real.sqrt (binarySymInfo (η m) / (Real.pi * ((2 * m + 1 : ℕ) : ℝ))))
      atTop (nhds 1) := by
  have hη_nhds : Tendsto η atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
    tendsto_nhdsWithin_iff.2 ⟨hη_lim, hη_pos.mono fun _ hm ↦ hm.ne'⟩
  have hd_lim : Tendsto (fun m ↦ Real.sqrt ((η m ^ 2 / 2) / binarySymInfo (η m)))
      atTop (nhds 1) := by
    have hinv : Tendsto (fun x : ℝ ↦ (binarySymInfo x / (x ^ 2 / 2))⁻¹)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      simpa using tendsto_binarySymInfo_div_sq.inv₀ one_ne_zero
    have hsqrt : Tendsto ((fun x ↦ Real.sqrt x) ∘ fun x : ℝ ↦ (x ^ 2 / 2) / binarySymInfo x)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      simpa only [Function.comp_def, inv_div, Real.sqrt_one] using
        (Real.continuous_sqrt.tendsto 1).comp hinv
    exact hsqrt.comp hη_nhds
  have hprod := tendsto_expected_abs_majoritySum_div_sqrt.mul hd_lim
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hη_pos, hη_lim.eventually (Icc_mem_nhds
    (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))] with m hηm hη_bnd
  have h1 : -1 ≤ η m := by linarith [hη_bnd.1]
  have h2 : η m ≤ 1 := by linarith [hη_bnd.2]
  rw [Set.projIcc_of_mem zero_le_one (⟨by linarith, by linarith⟩ : (1 + η m) / 2 ∈ Set.Icc 0 1),
    prop_gen_tight_expected_genError_eq (Nat.succ_pos _) h1 h2 (hY_meas m),
    integral_abs_majoritySum_eq_centralBinom (hY_meas m) (hY m)]
  have hn_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hd_pos : 0 < binarySymInfo (η m) :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos hηm) two_pos)
      (binarySymInfo_sub_half_sq_bounds hη_bnd.1 hη_bnd.2).1
  have hr1 : Real.sqrt ((η m ^ 2 / 2) / binarySymInfo (η m)) =
      (η m / Real.sqrt 2) / Real.sqrt (binarySymInfo (η m)) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hηm.le]
  have hr2 : Real.sqrt (2 * ((2 * m + 1 : ℕ) : ℝ) / Real.pi) =
      Real.sqrt 2 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) / Real.sqrt Real.pi := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul two_pos.le]
  have hr3 : Real.sqrt (binarySymInfo (η m) / (Real.pi * ((2 * m + 1 : ℕ) : ℝ))) =
      Real.sqrt (binarySymInfo (η m)) / (Real.sqrt Real.pi * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) := by
    rw [Real.sqrt_div hd_pos.le, Real.sqrt_mul hpi_pos.le]
  rw [hr1, hr2, hr3]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hsqrtn : Real.sqrt ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
  have hsqrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi_pos).ne'
  have hsqrtd : Real.sqrt (binarySymInfo (η m)) ≠ 0 := (Real.sqrt_pos.2 hd_pos).ne'
  field_simp
  rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt two_pos.le]; ring

/-- Proposition 3 (ratio to Theorem 1 bound): along odd $n = 2m + 1 \to \infty$ and
$\eta_m \downarrow 0$, the ratio of the noisy-majority expected generalization gap to the Theorem 1
upper bound $\sqrt{d(\eta_m) / (2(2m + 1))}$ converges to $\sqrt{2 / \pi}$. -/
theorem prop_gen_tight_tendsto_div_main_bound {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Y_seq : ∀ m, Fin (2 * m + 1) → Ω m → Bool}
    (hY_meas : ∀ m i, AEMeasurable (Y_seq m i) (P m))
    (hY : ∀ m, IsIIDSample (Y_seq m) (P m) uniformBoolMeasure)
    {η : ℕ → ℝ} (hη_pos : ∀ᶠ m in atTop, 0 < η m) (hη_lim : Tendsto η atTop (nhds 0)) :
    Tendsto (fun m ↦
      (∫ ωb, genError uniformBoolMeasure zeroOneLoss (noisyMajority (Y_seq m) ωb)
          (fun i ↦ Y_seq m i ωb.1)
          ∂((P m).prod (ProbabilityTheory.bernoulliMeasure true false
            (Set.projIcc 0 1 zero_le_one ((1 + η m) / 2))))) /
        Real.sqrt (binarySymInfo (η m) / (2 * ((2 * m + 1 : ℕ) : ℝ))))
      atTop (nhds (Real.sqrt (2 / Real.pi))) := by
  have h1 := (prop_gen_tight_tendsto_div_sqrt_pi hY_meas hY hη_pos hη_lim).mul_const
    (Real.sqrt (2 / Real.pi))
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [hη_pos, hη_lim.eventually (Icc_mem_nhds
    (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))] with m hηm hη_bnd
  have hn_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hd_pos : 0 < binarySymInfo (η m) :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos hηm) two_pos)
      (binarySymInfo_sub_half_sq_bounds hη_bnd.1 hη_bnd.2).1
  rw [Real.sqrt_div hd_pos.le, Real.sqrt_div hd_pos.le, Real.sqrt_div two_pos.le,
    Real.sqrt_mul hpi_pos.le, Real.sqrt_mul two_pos.le]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hsqrtn : Real.sqrt ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
  have hsqrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi_pos).ne'
  have hsqrtd : Real.sqrt (binarySymInfo (η m)) ≠ 0 := (Real.sqrt_pos.2 hd_pos).ne'
  field_simp

/-- Proposition 3 (asymptotic exactness of Theorem 4): for any odd-length i.i.d. uniform binary
sample family and any $\eta_m \in (0, 1]$, the coordinatewise correlation
$q_m = \frac{\eta_m}{2m + 1} \mathbb{E}|S_{2m+1}|$ tends to $0$, and the ratio of the achieved
expected generalization gap to the Theorem 4 individual-sample upper bound $\sqrt{d(q_m) / 2}$
converges to $1$. -/
theorem prop_gen_tight_individual_tendsto_one {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Y_seq : ∀ m, Fin (2 * m + 1) → Ω m → Bool}
    (hY_meas : ∀ m i, AEMeasurable (Y_seq m i) (P m))
    (hY : ∀ m, IsIIDSample (Y_seq m) (P m) uniformBoolMeasure)
    {η : ℕ → ℝ} (hη_pos : ∀ᶠ m in atTop, 0 < η m) (hη_le : ∀ᶠ m in atTop, η m ≤ 1) :
    let q : ℕ → ℝ := fun m ↦
      η m / ((2 * m + 1 : ℕ) : ℝ) * ∫ ω, |majoritySum (fun i ↦ Y_seq m i ω)| ∂(P m)
    Tendsto q atTop (nhds 0) ∧
      Tendsto (fun m ↦
        (∫ ωb, genError uniformBoolMeasure zeroOneLoss (noisyMajority (Y_seq m) ωb)
            (fun i ↦ Y_seq m i ωb.1)
            ∂((P m).prod (ProbabilityTheory.bernoulliMeasure true false
              (Set.projIcc 0 1 zero_le_one ((1 + η m) / 2))))) /
          Real.sqrt (binarySymInfo (q m) / 2))
        atTop (nhds 1) := by
  intro q
  have hq_eq : ∀ m : ℕ, q m = η m * ((m.centralBinom : ℝ) / (4 : ℝ) ^ m) := fun m ↦ by
    dsimp only [q]
    rw [integral_abs_majoritySum_eq_centralBinom (hY_meas m) (hY m)]
    have hodd : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hq_pos : ∀ᶠ m in atTop, 0 < q m := by
    filter_upwards [hη_pos] with m hηm
    rw [hq_eq m]
    have hcb : (0 : ℝ) < m.centralBinom := Nat.cast_pos.2 m.centralBinom_pos
    positivity
  have hq_lim : Tendsto q atTop (nhds 0) := by
    have hup : Tendsto (fun m : ℕ ↦ 1 / Real.sqrt (Real.pi * (m : ℝ))) atTop (nhds 0) := by
      have hmul : Tendsto (fun m : ℕ ↦ Real.pi * (m : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos
      have hsq : Tendsto (fun m : ℕ ↦ Real.sqrt (Real.pi * (m : ℝ))) atTop atTop :=
        (tendsto_atTop_atTop.2 fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦
          (le_max_left b 0).trans ((Real.sqrt_sq (le_max_right b 0)).symm.trans_le
            (Real.sqrt_le_sqrt hx))⟩).comp hmul
      exact tendsto_const_nhds.div_atTop hsq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (hq_pos.mono fun _ h ↦ h.le) ?_
    filter_upwards [hη_pos, hη_le, eventually_ge_atTop 1] with m hηm hη1 hm
    rw [hq_eq m]
    have hub := Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul hm
    have hcb_le : (m.centralBinom : ℝ) / (4 : ℝ) ^ m ≤ 1 / Real.sqrt (Real.pi * (m : ℝ)) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ m)]
      refine hub.le.trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right hη1 (by positivity)).trans (by simpa using hcb_le)
  have hq_nhds : Tendsto q atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨hq_lim, hq_pos⟩
  have hinv : Tendsto (fun m ↦ (Real.sqrt (binarySymInfo (q m) / 2) / (q m / 2))⁻¹)
      atTop (nhds 1) := by
    simpa using (tendsto_sqrt_binarySymInfo_div_two.comp hq_nhds).inv₀ one_ne_zero
  refine ⟨hq_lim, hinv.congr' ?_⟩
  filter_upwards [hη_pos, hη_le] with m hηm hη1
  have h1 : -1 ≤ η m := by linarith
  rw [Set.projIcc_of_mem zero_le_one (⟨by linarith, by linarith⟩ : (1 + η m) / 2 ∈ Set.Icc 0 1),
    prop_gen_tight_expected_genError_eq (Nat.succ_pos _) h1 hη1 (hY_meas m), inv_div]
  congr 1
  dsimp only [q]; ring

end WallisAsymptotics

end Papers.arxiv_2610_15847

end
